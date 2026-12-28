import Std
import PrefixRecurrence

/-! Verification without native_decide: many independent small limbs
can be processed by one kernel big-Nat multiplication/shift/mask.
This module proves exact no-carry semantics, including per-lane floor,
used to compress the residue D law rather than enumerate all lanes
separately. -/
namespace EP273.PackedLanes
set_option autoImplicit false

def pack (b : Nat) : List Nat→Nat
  | []=>0
  | x::xs=>2^b*pack b xs+x

def laneMask (b s n : Nat) : Nat := pack b (List.replicate n (2^(b-s)-1))

def packedShiftFloor (P b s n : Nat) : Nat := (P >>> s) &&& laneMask b s n

theorem pack_mul (b a : Nat) (xs : List Nat) :
    pack b xs*a=pack b (xs.map (fun x=>x*a)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.map_cons,Nat.add_mul,Nat.mul_assoc,ih]

theorem pack_add (b : Nat) (xs ys : List Nat)
    (h : xs.length=ys.length) :
    pack b xs+pack b ys=pack b (List.zipWith (·+·) xs ys) := by
  induction xs generalizing ys with
  | nil =>
    have he : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      simp only [pack,List.zipWith_cons_cons]
      rw [←ih ys he,Nat.mul_add]
      simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem low_bound (b s x : Nat) (hs : s≤b) (hx : x<2^b) :
    x/2^s<2^(b-s) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).2
  rw [←Nat.pow_add,Nat.sub_add_cancel hs]
  exact hx

theorem mask_digit_bound (b s : Nat) :
    2^(b-s)-1<2^b := by
  have h := Nat.pow_le_pow_right (show 1≤2 by decide) (Nat.sub_le b s)
  have hh := Nat.two_pow_pos (b-s)
  omega

/-- Per-lane exact floor after common shift; high bits of the next
lane are removed by the repeated low mask, not treated as carries. -/
theorem packedShiftFloor_correct (b s : Nat) (xs : List Nat)
    (hs : s≤b) (hx : ∀ x∈xs,x<2^b) :
    packedShiftFloor (pack b xs) b s xs.length=
      pack b (xs.map (fun x=>x/2^s)) := by
  induction xs with
  | nil => simp [packedShiftFloor,laneMask,pack]
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have hxrest : ∀ z∈xs,z<2^b := fun z hz => hx z (by simp [hz])
    have hh := ih hxrest
    have hlow := low_bound b s x hs hx0
    have hpow : 2^(b-s)≤2^b :=
      Nat.pow_le_pow_right (show 1≤2 by decide) (Nat.sub_le b s)
    have hlow' : x/2^s<2^b := Nat.lt_of_lt_of_le hlow hpow
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [packedShiftFloor,Nat.testBit_and,Nat.testBit_shiftRight,
      laneMask,List.length_cons,List.replicate_succ,pack,List.map_cons]
    rw [Nat.testBit_two_pow_mul_add _ hx0,
      Nat.testBit_two_pow_mul_add _ (mask_digit_bound b s),
      Nat.testBit_two_pow_mul_add _ hlow']
    by_cases hj : j<b
    · rw [if_pos hj,if_pos hj,Nat.testBit_two_pow_sub_one]
      by_cases ht : j<b-s
      · have hsj : s+j<b := by omega
        rw [if_pos hsj,show decide (j<b-s)=true from decide_eq_true ht,Bool.and_true,
          Nat.testBit_div_two_pow]
        rw [Nat.add_comm s j]
      · rw [show decide (j<b-s)=false from decide_eq_false ht,Bool.and_false]
        symm
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlow
          (Nat.pow_le_pow_right (show 1≤2 by decide) (by omega : b-s≤j)))
    · have hsj : ¬ s+j<b := by omega
      rw [if_neg hj,if_neg hj,if_neg hsj]
      have hhi := congrArg (fun P => Nat.testBit P (j-b)) hh
      simp only [packedShiftFloor,Nat.testBit_and,Nat.testBit_shiftRight,laneMask] at hhi
      have he : s+j-b=s+(j-b) := by omega
      rw [he]
      exact hhi

/-- One multiplication and mask implements the complete independent
floor of a source histogram, provided the product in a lane fits. -/
theorem packedMulFloor_correct (b s a : Nat) (xs : List Nat)
    (hs : s≤b) (h : ∀ x∈xs,x*a<2^b) :
    packedShiftFloor (pack b xs*a) b s xs.length =
      pack b (xs.map (fun x=>x*a/2^s)) := by
  rw [pack_mul,←List.length_map (fun x=>x*a)]
  rw [packedShiftFloor_correct b s _ hs (by
    intro x hx
    obtain ⟨y,hy,he⟩:=List.mem_map.mp hx
    rw [←he]
    exact h y hy)]
  rw [List.map_map]
  rfl

/-- Exact bound for the concrete 128-bit lane choice: represented
individual mass <3·2^52 and annulus probability ≤2^52. -/
theorem concrete_lane_fit (x a : Nat) (hx : x<3*2^52) (ha : a≤2^52) :
    x*a<2^128 := by
  have hh := Nat.mul_le_mul (show x≤3*2^52 from by omega) ha
  exact Nat.lt_of_le_of_lt hh (by decide)

/-- Extract the bits of one lane, including zero beyond the packed
list. This is the semantic bridge for a vector permutation. -/
theorem pack_bit (b i j : Nat) (xs : List Nat) (hj : j<b)
    (hx : ∀ x∈xs,x<2^b) :
    (pack b xs).testBit (b*i+j)=(xs[i]?.getD 0).testBit j := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [pack]
    | cons x xs =>
      have hx0 := hx x (by simp)
      simp only [pack,Nat.mul_zero,Nat.zero_add,List.getElem?_cons_zero,Option.getD_some]
      rw [Nat.testBit_two_pow_mul_add _ hx0,if_pos hj]
  | succ i ih =>
    cases xs with
    | nil => simp [pack]
    | cons x xs =>
      have hx0 := hx x (by simp)
      simp only [pack,List.getElem?_cons_succ]
      rw [Nat.testBit_two_pow_mul_add _ hx0]
      have he : b*(i+1)+j=b*i+j+b := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hnot : ¬ b*(i+1)+j<b := by rw [he]; omega
      rw [if_neg hnot,he,Nat.add_sub_cancel]
      exact ih xs (fun z hz=>hx z (by simp [hz]))

/-- Lane mask whose complete low b bits are exactly the selected
boolean lane predicate. -/
def indexedMask (b n : Nat) (f : Nat→Bool) : Nat :=
    pack b ((List.range n).map (fun i=>if f i then 2^b-1 else 0))

theorem indexedMask_bit (b n i j : Nat) (f : Nat→Bool)
    (hi : i<n) (hj : j<b) :
    (indexedMask b n f).testBit (b*i+j)=f i := by
  unfold indexedMask
  have hx : ∀ x∈(List.range n).map (fun i=>if f i then 2^b-1 else 0),x<2^b := by
    intro x hx
    obtain ⟨k,hk,he⟩:=List.mem_map.mp hx
    rw [←he]
    have hpos := Nat.two_pow_pos b
    split <;> omega
  rw [pack_bit b i j _ hj hx,List.getElem?_map]
  have hh : (List.range n)[i]?=some i := by
    rw [List.getElem?_eq_getElem (by simp [hi])]
    simp
  rw [hh]
  cases hf : f i <;> simp [hf,hj]

/-- Signed cyclic shift of one mixed-radix coordinate. The output mask
chooses the backward source with or without an axis wrap. Nothing is
shifted across independently packed lanes. -/
def axisDigit (i stride k : Nat) : Nat := (i/stride)%k
def axisSource (i stride k a : Nat) : Nat :=
  if a≤axisDigit i stride k then i-a*stride else i+(k-a)*stride

def axisMask (b n stride k a : Nat) : Nat :=
  indexedMask b n (fun i=>decide (a≤axisDigit i stride k))

def axisRotate (P b n stride k a : Nat) : Nat :=
  (((P <<< (b*(a*stride))) &&& axisMask b n stride k a) |||
  ((P >>> (b*((k-a)*stride))) &&&
    indexedMask b n (fun i=>decide (¬ a≤axisDigit i stride k))))

theorem axisDigit_le_index (i stride k a : Nat)
    (hs : 0<stride) (ha : a≤axisDigit i stride k) :
    a*stride≤i := by
  have hm : (i/stride)%k≤i/stride:=Nat.mod_le _ _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans ha hm)) (Nat.div_mul_le_self _ _)

theorem axisRotate_bit (P b n stride k a i j : Nat)
    (hs : 0<stride) (hi : i<n) (hj : j<b) :
    (axisRotate P b n stride k a).testBit (b*i+j)=
      P.testBit (b*(axisSource i stride k a)+j) := by
  unfold axisRotate axisMask axisSource
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rw [indexedMask_bit b n i j _ hi hj,indexedMask_bit b n i j _ hi hj]
  by_cases ha : a≤axisDigit i stride k
  · have hindex := axisDigit_le_index i stride k a hs ha
    have hshift : b*(a*stride)≤b*i+j := by
      have hm := Nat.mul_le_mul_left b hindex
      omega
    have heq : b*i+j-b*(a*stride)=b*(i-a*stride)+j := by
      have hm := Nat.mul_le_mul_left b hindex
      rw [Nat.mul_sub]
      omega
    simp [ha,hshift,heq]
  · have heq : b*((k-a)*stride)+(b*i+j)=b*(i+(k-a)*stride)+j := by
      rw [Nat.mul_add]
      omega
    simp [ha,heq]

-- Concrete kernel-checked packed coordinate shift (stride2 axis3, shift1).
example : axisRotate (pack 8 [1,2,3,4,5,6,7,8,9,10,11,12]) 8 12 2 3 1 =
    pack 8 [5,6,1,2,3,4,11,12,7,8,9,10] := by decide

#print axioms pack_bit
#print axioms indexedMask_bit
#print axioms axisRotate_bit
/-- A packed histogram's total mass is a single modulus operation
when the total lies below the radix minus one: B ≡ 1 mod (B-1).
This avoids unpacking any of the 5760 lanes. -/
theorem pack_sum_mod (b : Nat) (xs : List Nat) :
    pack b xs%(2^b-1)=xs.sum%(2^b-1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.sum_cons]
    have hB : 2^b=(2^b-1)+1 := by have h := Nat.two_pow_pos b; omega
    have he : 2^b*pack b xs=((2^b-1)*pack b xs)+pack b xs := by
      rw [hB,Nat.add_mul,Nat.one_mul]
      -- The preceding rewrite also rewrites the leading radix in the subtraction;
      -- the subtraction cancels a final one.
      simp
    rw [he,Nat.add_assoc,Nat.mul_add_mod]
    rw [Nat.add_mod (pack b xs) x (2^b-1),ih]
    simpa [Nat.add_comm] using (Nat.add_mod xs.sum x (2^b-1)).symm

theorem pack_sum_exact (b : Nat) (xs : List Nat) (h : xs.sum<2^b-1) :
    pack b xs%(2^b-1)=xs.sum := by
  rw [pack_sum_mod,Nat.mod_eq_of_lt h]

/-- Closed form repeated mask, checked against the literal list mask
at the production widths. -/
def fastFloorMask (b s n : Nat) : Nat :=
  ((2^(b*n)-1)/(2^b-1))*(2^(b-s)-1)

def fastAxisLow (b n stride k : Nat) : Nat :=
  ((2^(b*n)-1)/(2^(b*stride*k)-1))*(2^(b*stride)-1)

def fastAxisHigh (b n stride k : Nat) : Nat :=
  (2^(b*n)-1) ^^^ fastAxisLow b n stride k

def fastAxisRotate (P b n stride k : Nat) : Nat :=
  (((P <<< (b*stride)) &&& fastAxisHigh b n stride k) |||
    ((P >>> (b*((k-1)*stride))) &&& fastAxisLow b n stride k))

theorem fastAxisRotate_eq (P b n stride k : Nat)
    (hLow : fastAxisLow b n stride k =
      indexedMask b n (fun i=>decide (¬1≤axisDigit i stride k)))
    (hHigh : fastAxisHigh b n stride k=axisMask b n stride k 1) :
    fastAxisRotate P b n stride k=axisRotate P b n stride k 1 := by
  unfold fastAxisRotate axisRotate
  rw [hLow,hHigh,Nat.one_mul]

#print axioms pack_sum_mod
#print axioms pack_sum_exact
#print axioms fastAxisRotate_eq
/-- General geometric packing identity; unlike reducing a 5760-long
recursive list, this proves the fast mask for every vector length. -/
theorem pack_replicate_closed (b n x : Nat) (hb : 0<b) :
    pack b (List.replicate n x)=((2^(b*n)-1)/(2^b-1))*x := by
  let B:=2^b
  have hB : 1<B := by
    have hh : 2^1≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
    change 2≤2^b at hh
    change 1<2^b
    omega
  have hgeom : pack b (List.replicate n x)=EP273.PrefixRecurrence.geom B n*x := by
    induction n with
    | zero => simp [pack,EP273.PrefixRecurrence.geom]
    | succ n ih =>
      simp only [List.replicate_succ,pack,EP273.PrefixRecurrence.geom,Nat.add_mul,Nat.one_mul]
      rw [ih]
      simp [B,Nat.mul_assoc]
  have ht := EP273.PrefixRecurrence.geom_telescopes B n (by omega)
  have he : B^n-1=(B-1)*EP273.PrefixRecurrence.geom B n := by omega
  rw [hgeom,Nat.pow_mul]
  change _=( (B^n-1)/(B-1))*x
  rw [he,Nat.mul_div_cancel_left _ (by omega)]

theorem fastFloorMask_correct (b s n : Nat) (hb : 0<b) :
    fastFloorMask b s n=laneMask b s n := by
  unfold fastFloorMask laneMask
  exact (pack_replicate_closed b n (2^(b-s)-1) hb).symm

/-- Mixed radix local coordinate decomposition. -/
theorem mixed_local (i stride k : Nat) (hs : 0<stride) (hk : 0<k) :
    i%(stride*k)=stride*axisDigit i stride k+i%stride := by
  unfold axisDigit
  have h1:=Nat.div_add_mod i stride
  have h2:=Nat.div_add_mod (i/stride) k
  have h3 : i=(stride*k)*((i/stride)/k)+stride*((i/stride)%k)+i%stride := by
    have he : stride*(i/stride)=
      stride*k*((i/stride)/k)+stride*((i/stride)%k) := by
      calc
        _ = stride*(k*((i/stride)/k)+(i/stride)%k) := congrArg (fun t=>stride*t) h2.symm
        _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]
    rw [he] at h1
    exact h1.symm
  have hmod := Nat.mod_lt i hs
  have hdig := Nat.mod_lt (i/stride) hk
  have hle : stride*((i/stride)%k+1)≤stride*k :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add,Nat.mul_one] at hle
  have hb : stride*((i/stride)%k)+i%stride<stride*k := by omega
  calc
    _ = ((stride*k)*((i/stride)/k)+(stride*((i/stride)%k)+i%stride))%(stride*k) := by
      rw [←Nat.add_assoc,←h3]
    _ = _ := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hb]

/-- The compact periodic low mask, for a full mixed-radix roster,
selects exactly those lanes whose selected coordinate is zero. -/
theorem fastAxisLow_bit (b stride k blocks i j : Nat)
    (hb : 0<b) (hs : 0<stride) (hk : 0<k)
    (hi : i<stride*k*blocks) (hj : j<b) :
    (fastAxisLow b (stride*k*blocks) stride k).testBit (b*i+j)=
      decide (¬1≤axisDigit i stride k) := by
  let B:=b*stride*k
  have hB : 0<B := Nat.mul_pos (Nat.mul_pos hb hs) hk
  have hmul : b*(stride*k*blocks)=B*blocks := by simp [B,Nat.mul_assoc]
  have he : fastAxisLow b (stride*k*blocks) stride k =
      pack B (List.replicate blocks (2^(b*stride)-1)) := by
    unfold fastAxisLow
    rw [hmul]
    exact (pack_replicate_closed B blocks (2^(b*stride)-1) hB).symm
  rw [he]
  let quotient := i/(stride*k)
  let rem := i%(stride*k)
  have hdec := Nat.div_add_mod i (stride*k)
  have hq : quotient<blocks := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs hk)).2 (by
    simpa [Nat.mul_comm] using hi)
  have hl : rem<stride*k := Nat.mod_lt i (Nat.mul_pos hs hk)
  have hbit : b*rem+j<B := by
    have hh := Nat.mul_le_mul_left b (show rem+1≤stride*k from by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    dsimp [B]
    rw [Nat.mul_assoc]
    omega
  have hindex : b*i+j=B*quotient+(b*rem+j) := by
    dsimp [B,quotient,rem]
    have hh := congrArg (fun t=>b*t) hdec
    dsimp only at hh
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at hh
    omega
  rw [hindex]
  have hsmall : 2^(b*stride)-1<2^B := by
    have hle : b*stride≤B := by
      dsimp [B]
      have hh := Nat.mul_le_mul_left (b*stride) (show 1≤k from by omega)
      simpa using hh
    have hh := Nat.pow_le_pow_right (show 1≤2 by decide) hle
    have hp := Nat.two_pow_pos (b*stride)
    omega
  rw [pack_bit B quotient (b*rem+j) _ hbit (by
      intro x hx
      have hx' : x=2^(b*stride)-1 := List.eq_of_mem_replicate hx
      rw [hx']; exact hsmall)]
  rw [List.getElem?_replicate_of_lt hq]
  simp only [Option.getD_some,Nat.testBit_two_pow_sub_one]
  have hl1 : rem<stride ↔ ¬1≤axisDigit i stride k := by
    change i%(stride*k)<stride ↔ _
    rw [mixed_local i stride k hs hk]
    constructor
    · intro h hh
      have hbase := Nat.mul_le_mul_left stride hh
      rw [Nat.mul_one] at hbase
      omega
    · intro h
      have z : axisDigit i stride k=0 := by omega
      rw [z,Nat.mul_zero,Nat.zero_add]
      exact Nat.mod_lt i hs
  have hl2 : b*rem+j<b*stride ↔ rem<stride := by
    constructor
    · intro h
      by_cases ht : rem<stride
      · exact ht
      · have hh := Nat.mul_le_mul_left b (show stride≤rem from by omega)
        omega
    · intro h
      have hh := Nat.mul_le_mul_left b (show rem+1≤stride from by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
  by_cases h : rem<stride
  · rw [decide_eq_true (hl2.mpr h),decide_eq_true (hl1.mp h)]
  · have hh1 : ¬b*rem+j<b*stride := fun z=>h (hl2.mp z)
    have hh2 : ¬(¬1≤axisDigit i stride k) := fun z=>h (hl1.mpr z)
    rw [decide_eq_false hh1,decide_eq_false hh2]

theorem fastAxisHigh_bit (b stride k blocks i j : Nat)
    (hb : 0<b) (hs : 0<stride) (hk : 0<k)
    (hi : i<stride*k*blocks) (hj : j<b) :
    (fastAxisHigh b (stride*k*blocks) stride k).testBit (b*i+j)=
      decide (1≤axisDigit i stride k) := by
  unfold fastAxisHigh
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,fastAxisLow_bit b stride k blocks i j hb hs hk hi hj]
  have hbit : b*i+j<b*(stride*k*blocks) := by
    have hh := Nat.mul_le_mul_left b (show i+1≤stride*k*blocks from by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  simp [hbit]
  by_cases h : 1≤axisDigit i stride k <;> simp [h] <;> omega

/-- The closed-form mask implementation gives the exact same local
transport semantics as symbolic cyclic coordinate rotation. -/
theorem fastAxisRotate_bit (P b stride k blocks i j : Nat)
    (hb : 0<b) (hs : 0<stride) (hk : 0<k)
    (hi : i<stride*k*blocks) (hj : j<b) :
    (fastAxisRotate P b (stride*k*blocks) stride k).testBit (b*i+j)=
      P.testBit (b*(axisSource i stride k 1)+j) := by
  unfold fastAxisRotate axisSource
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rw [fastAxisHigh_bit b stride k blocks i j hb hs hk hi hj,
    fastAxisLow_bit b stride k blocks i j hb hs hk hi hj]
  by_cases ha : 1≤axisDigit i stride k
  · have hindex := axisDigit_le_index i stride k 1 hs ha
    simp only [Nat.one_mul] at hindex
    have hm := Nat.mul_le_mul_left b hindex
    have hshift : b*stride≤b*i+j := by omega
    have heq : b*i+j-b*stride=b*(i-stride)+j := by rw [Nat.mul_sub]; omega
    simp [ha,hshift,heq]
  · have heq : b*((k-1)*stride)+(b*i+j)=b*(i+(k-1)*stride)+j := by
      rw [Nat.mul_add]
      omega
    simp [ha,heq]

#print axioms pack_replicate_closed
#print axioms fastFloorMask_correct
#print axioms mixed_local
#print axioms fastAxisLow_bit
#print axioms fastAxisRotate_bit
-- Small kernel checked concrete lanes, no native arithmetic oracle.
example :
  packedShiftFloor (pack 128 [4503599627370496,123456789012345,17,999]*112233445566)
    128 52 4 =
  pack 128 ([4503599627370496,123456789012345,17,999].map (fun x=>x*112233445566/2^52)) := by decide

#print axioms pack_mul
#print axioms pack_add
#print axioms packedShiftFloor_correct
#print axioms packedMulFloor_correct
#print axioms concrete_lane_fit
end EP273.PackedLanes

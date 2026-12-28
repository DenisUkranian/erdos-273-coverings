import PackedLanes

/-! Packed threshold and constant linear hinge arithmetic for the C
coefficient grid. Process any block of cells at a common slope and
intercept in a handful of big-Nat operations. All bit masks are
proved, and inactive terms are removed before subtraction. -/
namespace EP273.PackedHinge
open EP273.PackedLanes
set_option autoImplicit false

-- Simpler monotonicity lemma, retained for coefficient block verifiers.
theorem pack_mono (b : Nat) (xs ys : List Nat) (hL : xs.length=ys.length)
    (hV : ∀ i : Nat,i<xs.length → ys[i]?.getD 0≤xs[i]?.getD 0) :
    pack b ys≤pack b xs := by
  induction xs generalizing ys with
  | nil =>
    have he : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hL.symm)
    subst ys
    exact Nat.le_refl _
  | cons x xs ih =>
    cases ys with
    | nil => simp at hL
    | cons y ys =>
      have hv : y≤x := by simpa using hV 0 (by simp)
      have ht := ih ys (by simpa using hL) (by
        intro i hi
        simpa using hV (i+1) (by simp; omega))
      simp only [pack]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) hv

theorem pack_sub (b : Nat) (xs ys : List Nat)
    (hlen : xs.length=ys.length)
    (h : ∀ i : Nat, i<xs.length → ys[i]?.getD 0≤xs[i]?.getD 0) :
    pack b xs-pack b ys=pack b (List.zipWith (·-·) xs ys) := by
  induction xs generalizing ys with
  | nil =>
    have he : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst ys
    simp [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hh : xs.length=ys.length := by simpa using hlen
      have hxy : y≤x := by simpa using h 0 (by simp)
      have htail : ∀ i : Nat,i<xs.length → ys[i]?.getD 0≤xs[i]?.getD 0 := by
        intro i hi
        simpa using h (i+1) (by simp; omega)
      have hrec := ih ys hh htail
      have hle := pack_mono b xs ys hh htail
      have hle' := Nat.mul_le_mul_left (2^b) hle
      simp only [pack,List.zipWith_cons_cons]
      rw [←hrec,Nat.mul_sub]
      omega

theorem zip_replicate_map {α β γ : Type} (xs : List α) (y : β) (f : α→β→γ) :
    List.zipWith f xs (List.replicate xs.length y)=xs.map (fun x=>f x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,ih]

/-- Guard bit of a nonnegative difference in [0,2G): no borrow
between lanes is needed. -/
theorem guard_bit (b h k : Nat) (hb : 0<b)
    (hh : h<2^(b-1)) (hk : k≤2^(b-1)) :
    (2^(b-1)+h-k).testBit (b-1)=decide (k≤h) := by
  let G:=2^(b-1)
  have hG : 0<G:=Nat.two_pow_pos _
  have hlt : G+h-k<2*G := by omega
  rw [Nat.testBit_to_div_mod]
  change decide ((G+h-k)/G%2=1)=_
  by_cases ht : k≤h
  · have h1 : 1≤(G+h-k)/G :=
      (Nat.le_div_iff_mul_le hG).2 (by simp; omega)
    have h2 : (G+h-k)/G<2 := (Nat.div_lt_iff_lt_mul hG).2 hlt
    have he : (G+h-k)/G=1 := by omega
    simp [ht,he]
  · have h0 : (G+h-k)/G=0 := Nat.div_eq_of_lt (by omega)
    simp [ht,h0]

/-- Packed guard subtraction is exactly the lane-wise constant
threshold comparison; this proof is independent of the cell count. -/
def packedGuard (P b n k : Nat) : Nat :=
  P+pack b (List.replicate n (2^(b-1)))-pack b (List.replicate n k)

theorem packedGuard_eq (b k : Nat) (xs : List Nat) (hb : 0<b)
    (hh : ∀ h∈xs,h<2^(b-1)) (hk : k≤2^(b-1)) :
    packedGuard (pack b xs) b xs.length k=
      pack b (xs.map (fun h=>2^(b-1)+h-k)) := by
  unfold packedGuard
  rw [pack_add b xs _ (by simp)]
  have he : List.zipWith (·+·) xs (List.replicate xs.length (2^(b-1)))=
      xs.map (fun h=>2^(b-1)+h) := by
    rw [zip_replicate_map]
    simp [Nat.add_comm]
  rw [he]
  rw [pack_sub b _ _ (by simp) (by
    intro i hi
    have hli : i<xs.length := by simpa using hi
    rw [List.getElem?_replicate_of_lt hli,List.getElem?_map,List.getElem?_eq_getElem hli]
    simp
    omega)]
  have hzip : List.zipWith (·-·) (xs.map (fun h=>2^(b-1)+h))
      (List.replicate xs.length k)=xs.map (fun h=>2^(b-1)+h-k) := by
    rw [←List.length_map (as:=xs) (fun h => 2^(b-1)+h),zip_replicate_map,List.map_map]
    rfl
  rw [hzip]

theorem guarded_lane_active (b k i : Nat) (xs : List Nat)
    (hb : 0<b) (hh : ∀ h∈xs,h<2^(b-1)) (hk : k≤2^(b-1)) (hi : i<xs.length) :
    (packedGuard (pack b xs) b xs.length k).testBit (b*i+(b-1)) =
      decide (k≤xs[i]) := by
  rw [packedGuard_eq b k xs hb hh hk]
  have hpow : 2^(b-1)+2^(b-1)=2^b := by
    rw [←Nat.two_mul]
    have he : b=(b-1)+1 := by omega
    rw [he,Nat.pow_succ]
    simp [Nat.mul_comm]
  rw [pack_bit b i (b-1) _ (by omega) (by
    intro z hz
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hz
    rw [←he,←hpow]
    have H:=hh x hx
    omega)]
  rw [List.getElem?_map,List.getElem?_eq_getElem hi]
  try simp only [Option.map_some,Option.getD_some]
  exact guard_bit b xs[i] k hb (hh _ (List.getElem_mem hi)) hk

def activeBits (P b n k : Nat) : Nat :=
  packedShiftFloor (packedGuard P b n k) b (b-1) n

theorem activeBits_correct (b k : Nat) (xs : List Nat) (hb : 0<b)
    (hh : ∀ h∈xs,h<2^(b-1)) (hk : k≤2^(b-1)) :
    activeBits (pack b xs) b xs.length k=
      pack b (xs.map (fun h=>if k≤h then 1 else 0)) := by
  unfold activeBits
  rw [packedGuard_eq b k xs hb hh hk]
  rw [←List.length_map (as:=xs) (fun h => 2^(b-1)+h-k)]
  have hpow : 2^(b-1)+2^(b-1)=2^b := by
    calc
      _ = 2^(b-1)*2 := by rw [Nat.mul_two]
      _ = 2^((b-1)+1) := (Nat.pow_succ _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤b)]
  rw [packedShiftFloor_correct b (b-1) _ (by omega) (by
    intro z hz
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hz
    rw [←he,←hpow]
    have H:=hh x hx
    omega)]
  rw [List.map_map]
  apply congrArg (pack b)
  apply List.map_congr_left
  intro h hm
  have hlt:=hh h hm
  have hG:=Nat.two_pow_pos (b-1)
  by_cases he : k≤h
  · have h1 : 1≤(2^(b-1)+h-k)/2^(b-1) :=
      (Nat.le_div_iff_mul_le hG).2 (by simp; omega)
    have h2 : (2^(b-1)+h-k)/2^(b-1)<2 :=
      (Nat.div_lt_iff_lt_mul hG).2 (by rw [Nat.two_mul]; omega)
    simp [Function.comp_def,he]
    omega
  · have hz : (2^(b-1)+h-k)/2^(b-1)=0 := Nat.div_eq_of_lt (by omega)
    simp [Function.comp_def,he,hz]

/-- Selecting every lane by a Boolean predicate preserves exactly its
original digit and uses no hidden packed carry. -/
theorem pack_select (b : Nat) (xs : List Nat) (pred : Nat→Bool)
    (hx : ∀ x∈xs,x<2^b) :
    (pack b xs &&& pack b (xs.map (fun h=>if pred h then 2^b-1 else 0))) =
      pack b (xs.map (fun h=>if pred h then h else 0)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx0:=hx x (by simp)
    have hr := ih (fun x hx'=>hx x (by simp [hx']))
    have hmask : (if pred x then 2^b-1 else 0)<2^b := by
      have hpos:=Nat.two_pow_pos b
      split <;> omega
    have hret : (if pred x then x else 0)<2^b := by
      have hpos:=Nat.two_pow_pos b
      split <;> omega
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,pack,List.map_cons]
    rw [Nat.testBit_two_pow_mul_add _ hx0,Nat.testBit_two_pow_mul_add _ hmask,
      Nat.testBit_two_pow_mul_add _ hret]
    by_cases hi : i<b
    · rw [if_pos hi,if_pos hi,if_pos hi]
      cases hp : pred x <;> simp [hp,hi]
    · rw [if_neg hi,if_neg hi,if_neg hi]
      have hbit := congrArg (fun z=>Nat.testBit z (i-b)) hr
      simpa using hbit

def constantHinge (P b n k sl it : Nat) : Nat :=
  let A:=activeBits P b n k
  let M:=A*(2^b-1)
  (P &&& M)*sl-A*it

theorem zip_maps_same {α β γ δ : Type} (xs : List α) (f : α→β) (g : α→γ)
    (h : β→γ→δ) :
    List.zipWith h (xs.map f) (xs.map g)=xs.map (fun x=>h (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Complete block C arithmetic for one integer threshold bucket.
The active intercept hypothesis follows from the outward rounding
theorem in PrefixCore for source-rounded coefficients. -/
theorem constantHinge_correct (b k sl it : Nat) (xs : List Nat)
    (hb : 0<b) (hh : ∀ h∈xs,h<2^(b-1)) (hk : k≤2^(b-1))
    (hActive : ∀ h∈xs,k≤h → it≤h*sl) :
    constantHinge (pack b xs) b xs.length k sl it=
      pack b (xs.map (fun h=>if k≤h then h*sl-it else 0)) := by
  unfold constantHinge
  dsimp only
  rw [activeBits_correct b k xs hb hh hk]
  have hmask : pack b (xs.map (fun h=>if k≤h then 1 else 0))*(2^b-1)=
      pack b (xs.map (fun h=>if k≤h then 2^b-1 else 0)) := by
    rw [pack_mul,List.map_map]
    apply congrArg (pack b)
    apply List.map_congr_left
    intro h hm
    by_cases he : k≤h <;> simp [Function.comp_def,he]
  rw [hmask]
  have hs : pack b xs &&& pack b (xs.map (fun h=>if k≤h then 2^b-1 else 0)) =
      pack b (xs.map (fun h=>if k≤h then h else 0)) := by
    have he := pack_select b xs (fun h=>decide (k≤h)) (by
      intro x hx
      exact Nat.lt_of_lt_of_le (hh x hx) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    simpa using he
  rw [hs,pack_mul,pack_mul,List.map_map,List.map_map]
  rw [pack_sub _ _ _ (by simp) (by
    intro i hi
    have hi' : i<xs.length := by simpa using hi
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi']
    simp only [Option.map_some,Option.getD_some,Function.comp_def]
    by_cases ht : k≤xs[i]
    · simp [ht]
      exact hActive _ (List.getElem_mem hi') ht
    · simp [ht])]
  rw [zip_maps_same]
  apply congrArg (pack b)
  apply List.map_congr_left
  intro h hm
  by_cases ht : k≤h <;> simp [Function.comp_def,ht]

/-- Packed equality proves pointwise equality only when digits fit.
This rejects the tempting but unsound comparison of whole packed
integers by ≤ (a surplus elsewhere can hide a deficient lane). -/
theorem pack_equal_lane (b : Nat) (xs ys : List Nat) (i : Nat)
    (hxs : ∀ x∈xs,x<2^b) (hys : ∀ y∈ys,y<2^b)
    (he : pack b xs=pack b ys) :
    xs[i]?.getD 0=ys[i]?.getD 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<b
  · have hh := congrArg (fun z=>Nat.testBit z (b*i+j)) he
    change (pack b xs).testBit (b*i+j)=(pack b ys).testBit (b*i+j) at hh
    rw [pack_bit b i j xs hj hxs,pack_bit b i j ys hj hys] at hh
    exact hh
  · have hbound (zs : List Nat) (hz : ∀ z∈zs,z<2^b) : zs[i]?.getD 0<2^b := by
      by_cases hi : i<zs.length
      · rw [List.getElem?_eq_getElem hi]
        exact hz _ (List.getElem_mem hi)
      · have hn : zs[i]?=none := List.getElem?_eq_none (by omega)
        rw [hn]
        exact Nat.two_pow_pos _
    have hpow : 2^b≤2^j := Nat.pow_le_pow_right (show 1≤2 by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hbound xs hxs) hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hbound ys hys) hpow)]

structure Term where
  threshold : Nat
  slope : Nat
  intercept : Nat
deriving Repr

def termEval (r : Term) (h : Nat) : Nat :=
  if r.threshold≤h then r.slope*h-r.intercept else 0

def packedTerms (P b n : Nat) : List Term→Nat
  | []=>0
  | r::rs=>constantHinge P b n r.threshold r.slope r.intercept+packedTerms P b n rs

/-- Whole task C coefficient-vector from packed heights and all
activated threshold rows. This is a checked vector arithmetic
algorithm, not a claim that original heights or terms are verified. -/
theorem packedTerms_exact (b : Nat) (xs : List Nat) (rs : List Term)
    (hb : 0<b) (hh : ∀ h∈xs,h<2^(b-1))
    (ht : ∀ r∈rs,r.threshold≤2^(b-1))
    (ha : ∀ r∈rs,∀ h∈xs,r.threshold≤h → r.intercept≤h*r.slope) :
    packedTerms (pack b xs) b xs.length rs =
      pack b (xs.map (fun h=>EP273.ConditionalHinge.wt rs (fun r=>termEval r h))) := by
  induction rs with
  | nil =>
    clear hh ht ha
    have he : pack b (xs.map (fun _=>0))=0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [pack,ih]
    simpa [packedTerms,EP273.ConditionalHinge.wt] using he.symm
  | cons r rs ih =>
    have htail := ih (fun t ht'=>ht t (by simp [ht']))
      (fun t ht' h hh' hk=>ha t (by simp [ht']) h hh' hk)
    simp only [packedTerms,EP273.ConditionalHinge.wt]
    rw [constantHinge_correct b r.threshold r.slope r.intercept xs hb hh (ht r (by simp))
      (ha r (by simp)),htail]
    rw [pack_add b _ _ (by simp),zip_maps_same]
    apply congrArg (pack b)
    apply List.map_congr_left
    intro h hm
    simp [termEval,Nat.mul_comm]

/-- A compact block certificate checks the exact packed arithmetic
result before allowing a reported row array to be used. -/
def checkPackedBlock (P b n : Nat) (rs : List Term) (claimed : List Nat) : Bool :=
  decide (n=claimed.length) && decide (packedTerms P b n rs=pack b claimed)

theorem checkPackedBlock_sound (b : Nat) (heights claimed : List Nat) (rs : List Term)
    (hb : 0<b) (hh : ∀ h∈heights,h<2^(b-1))
    (ht : ∀ r∈rs,r.threshold≤2^(b-1))
    (ha : ∀ r∈rs,∀ h∈heights,r.threshold≤h → r.intercept≤h*r.slope)
    (hc : ∀ v∈claimed,v<2^b)
    (hcost : ∀ h∈heights,EP273.ConditionalHinge.wt rs (fun r=>termEval r h)<2^b)
    (hcheck : checkPackedBlock (pack b heights) b heights.length rs claimed=true)
    (i : Nat) (hi : i<heights.length) :
    claimed[i]?.getD 0=EP273.ConditionalHinge.wt rs (fun r=>termEval r heights[i]) := by
  have ⟨_,he⟩ := Bool.and_eq_true_iff.mp hcheck
  have hpack : packedTerms (pack b heights) b heights.length rs=pack b claimed :=
    of_decide_eq_true he
  rw [packedTerms_exact b heights rs hb hh ht ha] at hpack
  have hresult := pack_equal_lane b claimed
    (heights.map (fun h=>EP273.ConditionalHinge.wt rs (fun r=>termEval r h))) i hc
      (by intro y hy; obtain ⟨h,hh',he'⟩:=List.mem_map.mp hy; rw [←he']; exact hcost h hh')
      hpack.symm
  rw [List.getElem?_map,List.getElem?_eq_getElem hi] at hresult
  exact hresult

example :
    checkPackedBlock (pack 64 [0,1,7,35,299,4032]) 64 6
      [⟨2,100,150⟩,⟨7,1050,7000⟩,⟨0,3,0⟩]
      [0, 3, 921, 33205, 337597, 4641746] = true := by decide

#print axioms pack_equal_lane
#print axioms packedTerms_exact
#print axioms checkPackedBlock_sound
#print axioms activeBits_correct
#print axioms pack_select
#print axioms constantHinge_correct
#print axioms pack_sub
#print axioms pack_mono
#print axioms guard_bit
#print axioms packedGuard_eq
#print axioms guarded_lane_active
end EP273.PackedHinge

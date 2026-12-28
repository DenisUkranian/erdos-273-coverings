import PackedRowTransport
import PackedHinge

/-! Compressed concrete external42 E/D row implementation: one packed
D histogram and sixteen quotient-indexed E histograms per N.
Each positive power routes upper E slots entirely to D, source E
slot zero by disjoint masks, then applies one exact CRT permutation.
The proof below validates integer-lane sums under an explicit
no-carry budget; it never silently assumes that packed integers
compare componentwise. -/
namespace EP273.PackedLawRow
open EP273.ConditionalHinge
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PackedRowTransport
open EP273.PackedHinge
set_option autoImplicit false

def unpack (P b n : Nat) : List Nat :=
  (List.range n).map (fun i=>digit P b i)

theorem digit_bound (P b i : Nat) : digit P b i<2^b :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_unpack (P b n : Nat) (hb : 0<b) (hP : P<2^(b*n)) :
    pack b (unpack P b n)=P := by
  apply Nat.eq_of_testBit_eq
  intro j
  let i:=j/b
  let r:=j%b
  have hr : r<b := Nat.mod_lt j hb
  have hdec : b*i+r=j := Nat.div_add_mod j b
  rw [←hdec]
  have hh : ∀ x∈unpack P b n,x<2^b := by
    intro x hx
    obtain ⟨k,hk,he⟩:=List.mem_map.mp hx
    rw [←he]
    exact digit_bound _ _ _
  rw [pack_bit b i r _ hr hh]
  unfold unpack
  rw [List.getElem?_map]
  by_cases hi : i<n
  · rw [List.getElem?_eq_getElem (by simp [hi])]
    simp only [List.getElem_range]
    change (digit P b i).testBit r=P.testBit (b*i+r)
    rw [digit_bit]
    simp [hr]
  · have hi' : (List.range n)[i]?=none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
    rw [hi']
    change (0:Nat).testBit r=P.testBit (b*i+r)
    rw [Nat.zero_testBit]
    symm
    have hle := Nat.mul_le_mul_left b (show n≤i from by omega)
    have hpow := Nat.pow_le_pow_right (show 1≤2 by decide) (show b*n≤b*i+r from by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hP hpow)

theorem pack_sum_unpack (Ps : List Nat) (b n : Nat) (hb : 0<b)
    (hP : ∀ P∈Ps,P<2^(b*n)) :
    wt Ps (fun P=>P)=pack b ((List.range n).map (fun i=>wt Ps (fun P=>digit P b i))) := by
  induction Ps with
  | nil =>
    simp only [wt]
    have hh : ∀ xs : List Nat,pack b (xs.map (fun _=>0))=0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [pack,ih]
    exact (hh (List.range n)).symm
  | cons P Ps ih =>
    have h := hP P (by simp)
    have ht := ih (fun Q hQ=>hP Q (by simp [hQ]))
    simp only [wt]
    rw [ht]
    calc
      _ = pack b (unpack P b n)+pack b ((List.range n).map (fun i=>wt Ps (fun Q=>digit Q b i))) := by rw [pack_unpack P b n hb h]
      _ = _ := by unfold unpack; rw [pack_add _ _ _ (by simp),zip_maps_same]

theorem digit_sum_exact (Ps : List Nat) (b n i : Nat) (hb : 0<b)
    (hP : ∀ P∈Ps,P<2^(b*n))
    (hBudget : ∀ j<n,wt Ps (fun P=>digit P b j)<2^b) (hi : i<n) :
    digit (wt Ps (fun P=>P)) b i=wt Ps (fun P=>digit P b i) := by
  rw [pack_sum_unpack Ps b n hb hP]
  rw [digit_pack b i _ (by
    intro v hv
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hv
    rw [←he]
    exact hBudget j (List.mem_range.mp hj))]
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simp [hi])]
  simp

theorem mask_width (P M b n : Nat) (hP : P<2^(b*n)) :
    P &&& M<2^(b*n) := by
  apply Nat.lt_of_le_of_lt _ hP
  apply Nat.le_of_testBit
  intro i hi
  rw [Nat.testBit_and] at hi
  exact (Bool.and_eq_true_iff.mp hi).1

structure PackedRow where
  D : Nat
  E : Nat→Nat

def rowRound (x : PackedRow) (a : Nat) : PackedRow :=
  let rnd:=fun P=>((P*a)>>>52) &&& fastFloorMask 128 52 lanes
  ⟨rnd x.D,fun s=>rnd (x.E s)⟩

def ecandidates (x : PackedRow) (q j : Nat) : List Nat :=
    [x.D,x.E 0 &&& overflowMask0 128 q j]++
       (List.range' 1 15).map x.E

def route (x : PackedRow) (q j : Nat) : PackedRow :=
  if j=0 then x else
    ⟨wheelMultiply (wt (ecandidates x q j) id) 128 (q^j),
      fun t=>wheelMultiply (x.E 0 &&& surviveMask 128 q j t) 128 (q^j)⟩

/-- E→E exact target-slot digit in the implementation row. -/
theorem route_E_digit (x : PackedRow) (q j t i : Nat)
    (hj : 0<j) (hi : i<lanes) (hu : Nat.gcd (q^j) W=1) :
    ∃ r<lanes,(unitAt r*q^j)%W=unitAt i ∧
      digit ((route x q j).E t) 128 i=
        if unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=t
        then digit (x.E 0) 128 r else 0 := by
  unfold route
  rw [if_neg (by omega : j≠0)]
  exact retainedSlot_digit (x.E 0) 128 q j t i (by decide) hi hu

theorem mask_digit (P b n i : Nat) (f : Nat→Bool) (hi : i<n) (hb : 0<b) :
    digit (P &&& indexedMask b n f) b i=
      if f i then digit P b i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,Nat.testBit_and]
  by_cases hj : j<b
  · rw [indexedMask_bit b n i j f hi hj]
    cases h : f i <;> simp [h,hj,digit_bit]
  · cases h : f i <;> simp [h,hj,digit_bit]

theorem candidate_width (x : PackedRow) (q j : Nat)
    (hD : x.D<2^(128*lanes)) (hE : ∀ s<16,x.E s<2^(128*lanes)) :
    ∀ P∈ecandidates x q j,P<2^(128*lanes) := by
  intro P hP
  simp only [ecandidates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at hP
  rcases hP with (h|h)|⟨s,hs,h⟩
  · rwa [←h] at hD
  · rw [h]
    exact mask_width _ _ _ _ (hE 0 (by decide))
  · rw [←h]
    have hh := List.mem_range'_1.mp hs
    exact hE s (by omega)

/-- Exact D route at the destination lane. The scalar no-carry budget
is the actual sum of source masses in that lane, not a presumed
upper for C. All upper E slots overflow because q≥31,j≥1. -/
theorem route_D_digit (x : PackedRow) (q j i : Nat)
    (hj : 0<j) (hi : i<lanes) (hu : Nat.gcd (q^j) W=1)
    (hD : x.D<2^(128*lanes)) (hE : ∀ s<16,x.E s<2^(128*lanes))
    (budget : ∀ r<lanes,wt (ecandidates x q j) (fun P=>digit P 128 r)<2^128) :
    ∃ r<lanes,(unitAt r*q^j)%W=unitAt i ∧
      digit (route x q j).D 128 i=
        digit x.D 128 r+
        (if 240000<unitAt r*q^j then digit (x.E 0) 128 r else 0)+
        wt (List.range' 1 15) (fun s=>digit (x.E s) 128 r) := by
  unfold route
  rw [if_neg (by omega : j≠0)]
  obtain ⟨r,hr,hm,hd⟩ := wheelMultiply_digit (wt (ecandidates x q j) id) 128 (q^j) i
    (by decide) hi hu
  refine ⟨r,hr,hm,?_⟩
  rw [hd]
  change digit (wt (ecandidates x q j) (fun P=>P)) 128 r=_
  rw [digit_sum_exact (ecandidates x q j) 128 lanes r (by decide)
    (candidate_width x q j hD hE) budget hr]
  unfold ecandidates overflowMask0
  simp only [List.cons_append,List.nil_append,wt]
  rw [mask_digit _ _ _ _ _ hr (by decide)]
  have he (xs : List Nat) : wt (xs.map x.E) (fun P=>digit P 128 r)=
      wt xs (fun s=>digit (x.E s) 128 r) := by
    induction xs with
    | nil => rfl
    | cons s xs ih => simp [wt,ih]
  rw [he]
  simp [Nat.add_assoc]

def zeroRow : PackedRow := ⟨0,fun _=>0⟩
def addRow (x y : PackedRow) : PackedRow := ⟨x.D+y.D,fun s=>x.E s+y.E s⟩
def sumRow (xs : List PackedRow) : PackedRow := xs.foldl addRow zeroRow

/-- Entire destination-N source update. Only four predecessor N
values are read: N/(e+1) for e=0,1,2,3 when exactly divisible.
The source annulus product is rounded before any j fanout. -/
def stageRow (old : Nat→PackedRow) (q c N : Nat) : PackedRow :=
  sumRow ([0,1,2,3].flatMap (fun e=>
    if N%(e+1)=0 ∧ N≤2048 then
      let rounded:=rowRound (old (N/(e+1))) (EP273.PrefixRecurrence.lowerAnnulus q c 1000 (2^52) e)
      (List.range (e+1)).map (fun j=>route rounded q j)
    else []))

#print axioms pack_unpack
#print axioms pack_sum_unpack
#print axioms digit_sum_exact
#print axioms route_E_digit
#print axioms route_D_digit
end EP273.PackedLawRow

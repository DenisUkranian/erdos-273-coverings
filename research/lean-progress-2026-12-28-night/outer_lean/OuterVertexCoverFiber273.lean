import OuterResidualIncidence273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- A pivot vertex cover for a rectangle inventory means fixing H
leaves at most one unfixed coordinate in each original support.
This allows arbitrary rank and multiplicity, as long as the particular
block H has this incidence property. In a pair star, its center is
such a block. -/
def pivotVertexCover (L : LiteralEvents) (E H : List Nat) : Prop :=
  ∀ e∈E,(pivotSupport L H e).length≤1

theorem pivot_vertex_mixed_empty (L : LiteralEvents) (E H : List Nat) (y : Assignment)
    (hc : pivotVertexCover L E H) : pivotMixed L E H y=[] := by
  cases hs : pivotMixed L E H y with
  | nil => rfl
  | cons e es =>
    have he : e∈pivotMixed L E H y := by rw [hs]; simp
    have hh := List.mem_filter.mp he
    have h := hh.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hle:=hc e hh.1
    omega

/-- Exact fiber-completion criterion. For a valid pivot choice whose
remaining pure domains are nonempty, no mixed labels remain, so the
entire original family has a real survivor. A star fiber is completed
only if some leaf domain is ENTIRELY removed, not just partially
covered or has positive expected loss. -/
theorem pivot_vertex_fiber_survives (L : LiteralEvents) (E H : List Nat) (y : Assignment)
    (hc : pivotVertexCover L E H)
    (hpiv : ∀ p∈H,y p∈L.realAtoms p)
    (hsafe : pivotInternalSafe L E H y)
    (hrest : ∀ p∈(pivotLiteral L E H y).space.coords,
      ∃ a,a∈pivotRealAtoms L E H y p) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L E z=true := by
  classical
  let x : Assignment := fun p=>if hp:p∈(pivotLiteral L E H y).space.coords
      then Classical.choose (hrest p hp) else 0
  have hx : ∀ p∈(pivotLiteral L E H y).space.coords,x p∈(pivotLiteral L E H y).realAtoms p := by
    intro p hp
    simp only [x,dif_pos hp]
    exact Classical.choose_spec (hrest p hp)
  have hav : avoidGate (pivotLiteral L E H y) (pivotMixed L E H y) x=true := by
    rw [pivot_vertex_mixed_empty L E H y hc]
    rfl
  exact pivot_extend_survivor L E H y x hpiv hsafe hx hav

/-- Invalid pivot assignments cost 1, valid assignments cost their
internal-hit flag plus the number of empty outside fibers. Exact
union accounting uses a common finite law, not independent events. -/
noncomputable def invalidPivotFlag (L : LiteralEvents) (H : List Nat) (y : Assignment) : Nat := by
  classical
  exact if ∀ p∈H,y p∈L.realAtoms p then 0 else 1

noncomputable def internalHitFlag (L : LiteralEvents) (E H : List Nat) (y : Assignment) : Nat := by
  classical
  exact if pivotInternalSafe L E H y then 0 else 1

def emptyFiberFlag (L : LiteralEvents) (E H : List Nat) (y : Assignment) (p : Nat) : Nat :=
  if pivotRealAtoms L E H y p=[] then 1 else 0

noncomputable def fiberCharge (L : LiteralEvents) (E H : List Nat) (y : Assignment) : Nat :=
  invalidPivotFlag L H y + internalHitFlag L E H y +
    nsum (emptyFiberFlag L E H y) (pivotLiteral L E H y).space.coords

theorem fiber_charge_survives (L : LiteralEvents) (E H : List Nat) (y : Assignment)
    (hc : pivotVertexCover L E H) (h : fiberCharge L E H y<1) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L E z=true := by
  classical
  have hpiv : ∀ p∈H,y p∈L.realAtoms p := by
    apply Classical.byContradiction
    intro hn
    simp only [fiberCharge,invalidPivotFlag,if_neg hn] at h
    omega
  have hs : pivotInternalSafe L E H y := by
    apply Classical.byContradiction
    intro hn
    simp only [fiberCharge,internalHitFlag,if_neg hn] at h
    omega
  have hnon : ∀ p∈(pivotLiteral L E H y).space.coords,∃ a,a∈pivotRealAtoms L E H y p := by
    intro p hp
    cases he:pivotRealAtoms L E H y p with
    | nil =>
      have hb : 1 ≤ nsum (emptyFiberFlag L E H y) (pivotLiteral L E H y).space.coords := by
        have ht := nsum_term_le (pivotLiteral L E H y).space.coords (emptyFiberFlag L E H y) p hp
        simpa [emptyFiberFlag,he] using ht
      unfold fiberCharge at h
      omega
    | cons a as => exact ⟨a,by simp⟩
  exact pivot_vertex_fiber_survives L E H y hc hpiv hs hnon

/-- Exact Fubini expands the expected fiber-completion charge into
invalid-pivot and internal-hit probabilities plus each leaf's full
completion probability. The leaves may be strongly correlated. -/
theorem fiber_charge_fubini (L : LiteralEvents) (E H : List Nat)
    (choices : List Nat) (w : Nat→Nat) (y : Nat→Assignment) :
    nsum (fun j=>w j*fiberCharge L E H (y j)) choices =
      nsum (fun j=>w j*invalidPivotFlag L H (y j)) choices +
      nsum (fun j=>w j*internalHitFlag L E H (y j)) choices +
      nsum (fun p=>nsum (fun j=>w j*emptyFiberFlag L E H (y j) p) choices) (pivotSpace L H).coords := by
  unfold fiberCharge
  have he : (fun j=>w j*(invalidPivotFlag L H (y j)+internalHitFlag L E H (y j)+
      nsum (emptyFiberFlag L E H (y j)) (pivotLiteral L E H (y j)).space.coords)) =
    (fun j=>w j*invalidPivotFlag L H (y j)+w j*internalHitFlag L E H (y j)+
      nsum (fun p=>w j*emptyFiberFlag L E H (y j) p) (pivotSpace L H).coords) := by
    funext j
    rw [Nat.mul_add,Nat.mul_add,nsum_mul_left]
    rfl
  rw [he,nsum_add,nsum_add,nsum_fubini]

theorem weighted_fiber_survives (L : LiteralEvents) (E H : List Nat)
    (choices : List Nat) (w : Nat→Nat) (y : Nat→Assignment)
    (hc : pivotVertexCover L E H)
    (h : nsum (fun j=>w j*invalidPivotFlag L H (y j)) choices +
      nsum (fun j=>w j*internalHitFlag L E H (y j)) choices +
      nsum (fun p=>nsum (fun j=>w j*emptyFiberFlag L E H (y j) p) choices) (pivotSpace L H).coords <
      nsum (fun j=>w j*1) choices) :
    ∃ z : Assignment,(∀ p∈L.space.coords,z p∈L.realAtoms p) ∧ avoidGate L E z=true := by
  rw [←fiber_charge_fubini] at h
  obtain ⟨j,hj,hw,hsmall⟩:=weighted_strict_witness _ _ _ _ h
  exact fiber_charge_survives L E H (y j) hc hsmall

/-- Embed a successful exact vertex-cover fiber into the general
canonical pivot-choice budget. No real-existence premise is hidden:
a zero charge proves the selected outside domains are nonempty.
This provides a common source interface for rank-window and fiber
certificates. -/
theorem fiber_charge_to_pivot (L : LiteralEvents) (E H : List Nat) (y : Assignment)
    (hc : pivotVertexCover L E H) (hsub : ∀ p∈H,p∈L.space.coords)
    (h : fiberCharge L E H y<1) :
    pivotChoiceCharge L E H y=0 := by
  classical
  have hpiv : ∀ p∈H,y p∈L.realAtoms p := by
    apply Classical.byContradiction
    intro hn
    simp only [fiberCharge,invalidPivotFlag,if_neg hn] at h
    omega
  have hs : pivotInternalSafe L E H y := by
    apply Classical.byContradiction
    intro hn
    simp only [fiberCharge,internalHitFlag,if_neg hn] at h
    omega
  have hp : (∀ p∈H,p∈L.space.coords ∧ y p∈L.realAtoms p) ∧ pivotInternalSafe L E H y :=
    ⟨fun p hp=>⟨hsub p hp,hpiv p hp⟩,hs⟩
  unfold pivotChoiceCharge
  rw [if_pos hp,pivot_vertex_mixed_empty L E H y hc]
  have hzero : ∀ p∈(pivotLiteral L E H y).space.coords,
      criticalCharge (pivotLiteral L E H y) [] p=0 := by
    intro p hp
    have hh : pivotRealAtoms L E H y p≠[] := by
      intro he
      have hb : 1≤nsum (emptyFiberFlag L E H y) (pivotLiteral L E H y).space.coords := by
        have ht:=nsum_term_le _ (emptyFiberFlag L E H y) p hp
        simpa [emptyFiberFlag,he] using ht
      unfold fiberCharge at h
      omega
    have hcrit : ¬criticalAxis (pivotLiteral L E H y) [] p := by
      intro hc'
      apply hc'
      cases ha:pivotRealAtoms L E H y p with
      | nil => exact False.elim (hh ha)
      | cons a as => exact ⟨a,by simp [pivotLiteral,ha],by simp [clearAtom]⟩
    have hh' : (pivotLiteral L E H y).realAtoms p≠[] := hh
    simp only [criticalCharge,if_neg hh',if_neg hcrit]
  have hz := nsum_mono (criticalCharge (pivotLiteral L E H y) []) (fun _=>0)
    (pivotLiteral L E H y).space.coords (fun p hp=>Nat.le_of_eq (hzero p hp))
  have hsum : nsum (fun _=>0) (pivotLiteral L E H y).space.coords=0 := by
    generalize (pivotLiteral L E H y).space.coords = ps
    induction ps with
    | nil => rfl
    | cons p ps ih=> simp [nsum] at *; exact ih
  omega

theorem weighted_actual_vertex_fiber_excludes (xs : List Class) (coords inner : List Nat)
    (cut n : Nat) (ha : ExactCutAxes xs cut coords inner)
    (havoid : ∀ a∈xs,a.modulus∣prodNat inner→¬Hits a n)
    (H : List Nat) (y : Nat→Assignment) (choices : List Nat) (w : Nat→Nat)
    (hc : let L:=actualPivotLiteral xs coords inner ha.1 n
          let E:=actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)
          pivotVertexCover L E H)
    (hsub : ∀ p∈H,p∈coords)
    (h : let L:=actualPivotLiteral xs coords inner ha.1 n
         let E:=actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)
         nsum (fun j=>w j*fiberCharge L E H (y j)) choices < nsum (fun j=>w j*1) choices) :
    ¬IntCover xs := by
  let L:=actualPivotLiteral xs coords inner ha.1 n
  let E:=actualMixedEvents xs coords (fun d=>d) (innerPointSlots inner n)
  obtain ⟨j,_,_,hj⟩:=weighted_strict_witness _ _ _ _ h
  have h0 := fiber_charge_to_pivot L E H (y j) hc hsub hj
  have hcharge : actualPivotCharge xs coords inner ha.1 n H (y j)<2 := by
    unfold actualPivotCharge
    change pivotChoiceCharge L E H (y j)<2
    omega
  exact actual_pivot_excludes xs coords inner cut n ha havoid H (y j) hcharge

#print axioms fiber_charge_to_pivot
#print axioms weighted_actual_vertex_fiber_excludes
#print axioms pivot_vertex_fiber_survives
#print axioms fiber_charge_survives
#print axioms fiber_charge_fubini
#print axioms weighted_fiber_survives
end EP273.CliqueLLL

import External42MassInvariant
import SparseRouteMasks

/-! Semantic source key geometry of the packed law. The wheel/quotient
coordinates are not an assumed enumeration: every valid exact
source key decodes canonically, and every positive-power route
is classified by the same original nextKey definition. -/
namespace EP273.External42PackedBridge
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageAuto
open EP273.External42MassInvariant
open EP273.SparseRouteMasks
set_option autoImplicit false

def dkey (N i : Nat) : PriorKey := ⟨N,.residue (unitAt i)⟩
def ekey (N s i : Nat) : PriorKey := ⟨N,.exact (decode s i)⟩

def DivValid : DivKey→Prop
  | .exact v=>v≤240000 ∧ Nat.gcd v W=1
  | .residue r=>r<W ∧ Nat.gcd r W=1

def KeyValid (k : PriorKey) : Prop := 0<k.N ∧ k.N≤2048 ∧ DivValid k.v

theorem valid_ekey_decode (N v : Nat) (hv : DivValid (.exact v)) :
    slot v<16 ∧ lane v<lanes ∧ ekey N (slot v) (lane v)=⟨N,.exact v⟩ := by
  obtain ⟨hL,hV⟩:=decode_exact v hv.2
  exact ⟨slots16 v hv.1,hL,by simp [ekey,hV]⟩

theorem valid_dkey_decode (N r : Nat) (hv : DivValid (.residue r)) :
    indexOf r<lanes ∧ dkey N (indexOf r)=⟨N,.residue r⟩ := by
  obtain ⟨hL,hV⟩:=unitAt_index r hv.1 hv.2
  exact ⟨hL,by simp [dkey,hV]⟩

theorem decoded_unit (s i : Nat) : Nat.gcd (decode s i) W=1 := by
  unfold decode
  rw [Nat.gcd_mul_left_add_left]
  exact unitAt_unit i

theorem mod_unit (v : Nat) (h : Nat.gcd v W=1) : Nat.gcd (v%W) W=1 := by
  rw [←Nat.gcd_rec W v,Nat.gcd_comm W v,h]

theorem shifted_unit (v q j : Nat) (hv : Nat.gcd v W=1) (hq : Nat.gcd q W=1) :
    Nat.gcd (v*q^j) W=1 := by
  rw [Nat.gcd_mul_right_left_of_gcd_eq_one hv]
  exact Nat.gcd_pow_left_of_gcd_eq_one hq

theorem nextKey_valid (k : PriorKey) (q e j : Nat) (hk : KeyValid k)
    (hq : Nat.gcd q W=1) (hN : k.N*(e+1)≤2048) :
    KeyValid (nextKey W 240000 q e j k) := by
  refine ⟨Nat.mul_pos hk.1 (by omega),hN,?_⟩
  unfold nextKey
  cases hv : k.v with
  | exact v=>
    have h:=hk.2.2
    rw [hv] at h
    have hh:=shifted_unit v q j h.2 hq
    change DivValid (advanceKey W 240000 q j (.exact v))
    change DivValid (if v*q^j≤240000 then .exact (v*q^j) else .residue ((v*q^j)%W))
    by_cases hcut : v*q^j≤240000
    · rw [if_pos hcut]
      exact ⟨hcut,hh⟩
    · rw [if_neg hcut]
      exact ⟨Nat.mod_lt _ (by decide),mod_unit _ hh⟩
  | residue r=>
    have h:=hk.2.2
    rw [hv] at h
    change DivValid (advanceKey W 240000 q j (.residue r))
    exact ⟨Nat.mod_lt _ (by decide),mod_unit _ (shifted_unit r q j h.2 hq)⟩

/-- Literal D transport, no approximation for residue collisions. -/
theorem dkey_route (N i q e j : Nat) :
    nextKey W 240000 q e j (dkey N i)=
      ⟨N*(e+1),.residue ((unitAt i*q^j)%W)⟩ := rfl

/-- If the source exact key survives a positive q-power then it is in
source slot zero and the destination slot is precisely the tested
sparse interval. Every upper E slot instead goes to D. -/
theorem ekey_route_positive (N s i q e j : Nat) (hq : 31≤q) (hj : 0<j)
    (hi : i<lanes) :
    (if decode s i*q^j≤240000 then
       s=0 ∧ nextKey W 240000 q e j (ekey N s i)=
          ⟨N*(e+1),.exact (unitAt i*q^j)⟩
     else
       nextKey W 240000 q e j (ekey N s i)=
          ⟨N*(e+1),.residue ((unitAt i*q^j)%W)⟩) := by
  have hmod : decode s i%W=unitAt i := by
    unfold decode
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (show unitAt i<W from Nat.mod_lt _ (by decide))]
  have hslot : slot (decode s i)=s := by
    have hR : unitAt i<W := Nat.mod_lt _ (by decide)
    unfold slot decode
    rw [Nat.mul_comm W _]
    exact (Nat.div_eq_iff (by decide : 0<W)).2 (by omega)
  by_cases hv : decode s i*q^j≤240000
  · rw [if_pos hv]
    have hs:=surviving_positive_slot_zero (decode s i) q j hq hj hv
    rw [hslot] at hs
    refine ⟨hs,?_⟩
    subst s
    have h' : unitAt i*q^j≤240000 := by simpa [decode] using hv
    simp [ekey,decode,nextKey,advanceKey,h']
  · rw [if_neg hv]
    simp only [nextKey,ekey,advanceKey]
    rw [if_neg hv]
    have he:=residue_multiply (decode s i) (unitAt i) q j W
      (by rw [hmod,Nat.mod_eq_of_lt (show unitAt i<W from Nat.mod_lt _ (by decide))])
    rw [he]

/-- The exact positive route into a specified retained slot has one
and only one source residue. This is the geometric premise behind
route_E_digit and its sparse interval version. -/
theorem exact_destination_geometry (N s i t r q e j : Nat)
    (hq : 31≤q) (hj : 0<j) (hunit : Nat.gcd q W=1)
    (hi : i<lanes) (hr : r<lanes)
    (hvalid : decode t r≤240000) :
    (nextKey W 240000 q e j (ekey N s i)=ekey (N*(e+1)) t r) ↔
    (s=0 ∧ unitAt i*q^j≤240000 ∧
      slot (unitAt i*q^j)=t ∧ (unitAt i*q^j)%W=unitAt r) := by
  have hd:=ekey_route_positive N s i q e j hq hj hi
  have hR : unitAt r<W:=Nat.mod_lt _ (by decide)
  have hSlot : slot (decode t r)=t := by
    unfold slot decode
    rw [Nat.mul_comm W _]
    exact (Nat.div_eq_iff (by decide : 0<W)).2 (by omega)
  have hMod : decode t r%W=unitAt r := by
    unfold decode
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hR]
  by_cases h : decode s i*q^j≤240000
  · rw [if_pos h] at hd
    have hs:=hd.1
    subst s
    have hc : unitAt i*q^j≤240000 := by simpa [decode] using h
    have he:=hd.2
    rw [he]
    constructor
    · intro he'
      have hv : unitAt i*q^j=decode t r := by
        have hh:=congrArg PriorKey.v he'
        exact DivKey.exact.inj hh
      exact ⟨rfl,hc,by rw [hv,hSlot],by rw [hv,hMod]⟩
    · intro hh
      have hdec:=Nat.div_add_mod (unitAt i*q^j) W
      change W*(slot (unitAt i*q^j))+(unitAt i*q^j)%W=unitAt i*q^j at hdec
      rw [hh.2.2.1,hh.2.2.2] at hdec
      unfold ekey decode
      rw [←hdec]
  · rw [if_neg h] at hd
    rw [hd]
    constructor
    · intro hh
      have hh':=(congrArg PriorKey.v hh)
      cases hh'
    · intro hh
      have hs:=hh.1
      subst s
      have hc : decode 0 i*q^j≤240000 := by simpa [decode] using hh.2.1
      exact False.elim (h hc)

/-- Digit semantics relating the already-proved packed implementation
to the exact sparse source map. Width and actual mass invariant then
yield SourceOK automatically for all prefix rows. -/
def PackedRep (p : Nat→PackedRow) (xs : Sparse) : Prop :=
  ∀ N,(p N).D<2^(128*lanes) ∧
      (∀ s<16,(p N).E s<2^(128*lanes)) ∧
      (∀ i<lanes,digit (p N).D 128 i=weight xs (dkey N i)) ∧
      (∀ s<16,∀ i<lanes,digit ((p N).E s) 128 i=weight xs (ekey N s i))

theorem actual_sourceOK (p : Nat→PackedRow) (k : Nat)
    (h : PackedRep p (lawRun frozen31 (EP273.External42Budget.allRows.take k))) :
    ∀ N,SourceOK (p N) := by
  intro N
  refine ⟨(h N).1,(h N).2.1,?_,?_⟩
  · intro i hi
    rw [(h N).2.2.1 i hi]
    exact actual_source_mass_bound k (dkey N i)
  · intro s hs i hi
    rw [(h N).2.2.2 s hs i hi]
    exact actual_source_mass_bound k (ekey N s i)

#print axioms valid_ekey_decode
#print axioms nextKey_valid
#print axioms dkey_route
#print axioms ekey_route_positive
#print axioms exact_destination_geometry
#print axioms actual_sourceOK
end EP273.External42PackedBridge

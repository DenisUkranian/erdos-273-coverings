import External42ReindexD

/-! Mechanical source-law equivalence for every actual prefix stage.
The implementation uses packed Nat arithmetic but is interpreted
against the exact original sparse source-map recurrence, with no
native evaluation, hypothetical key uniqueness, or carry premise. -/
namespace EP273.External42PackedAllStages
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
open EP273.External42PackedBridge
open EP273.PackedStageScalar
open EP273.External42SourceMap
open EP273.External42ReindexD
open EP273.SparseRouteMasks
set_option autoImplicit false

def initialPacked (N : Nat) : PackedRow :=
  ⟨0,fun s=>if N=1 ∧ s=0 then oneLane 128 (indexOf 1) (2^52) else 0⟩

theorem initial_exact_geometry (N s i : Nat) (hi : i<lanes) :
    ekey N s i=⟨1,.exact 1⟩ ↔ N=1 ∧ s=0 ∧ i=indexOf 1 := by
  have h0 : unitAt 0=1 := by decide
  have hidx : indexOf 1=0 := by decide
  constructor
  · intro h
    have hn : N=1 := congrArg PriorKey.N h
    have hh : decode s i=1:=DivKey.exact.inj (congrArg PriorKey.v h)
    have hs : s=0 := by
      have h' := congrArg slot hh
      rw [decode_slot] at h'
      exact h'
    rw [hs] at hh
    have hu : unitAt i=1 := by simpa [decode] using hh
    have h' : i=0 := unitAt_injective i 0 hi (by decide) (hu.trans h0.symm)
    exact ⟨hn,hs,h'.trans hidx.symm⟩
  · rintro ⟨rfl,rfl,hi'⟩
    rw [hi',hidx]
    simp [ekey,decode,h0]

theorem initialPackedRep : PackedRep initialPacked frozen31 := by
  intro N
  have hSP : 2^52<2^128 := by decide
  have hidx : indexOf 1<lanes := by decide
  refine ⟨by exact Nat.two_pow_pos _,?_,?_,?_⟩
  · intro s hs
    change (if N=1 ∧ s=0 then oneLane 128 (indexOf 1) (2^52) else 0)<2^(128*lanes)
    split
    · exact oneLane_width _ _ _ _ hidx hSP
    · exact Nat.two_pow_pos _
  · intro i hi
    unfold initialPacked
    simp [digit,weight,frozen31,dkey,wt]
  · intro s hs i hi
    change digit (if N=1 ∧ s=0 then oneLane 128 (indexOf 1) (2^52) else 0) 128 i=_
    by_cases h : N=1 ∧ s=0
    · rw [if_pos h,oneLane_digit _ _ _ _ (by decide) hSP]
      unfold weight frozen31
      simp only [wt,Nat.add_zero]
      by_cases he : i=indexOf 1
      · rw [if_pos he,if_pos ((initial_exact_geometry N s i hi).mpr ⟨h.1,h.2,he⟩).symm]
      · rw [if_neg he,if_neg (fun hh=>he ((initial_exact_geometry N s i hi).mp hh.symm).2.2)]
    · rw [if_neg h]
      unfold weight frozen31
      simp only [wt,Nat.add_zero]
      rw [if_neg (fun hh=>h ⟨((initial_exact_geometry N s i hi).mp hh.symm).1,
        ((initial_exact_geometry N s i hi).mp hh.symm).2.1⟩)]
      simp [digit]

theorem initialUnique : Unique frozen31 := by simp [Unique,frozen31]
theorem initialValid : ∀ x∈frozen31,KeyValid x.1 := by
  intro x hx
  simp [frozen31] at hx
  subst x
  change 0<1 ∧ 1≤2048 ∧ 1≤240000 ∧ Nat.gcd 1 W=1
  decide

def packedRun (p : Nat→PackedRow) (rs : List BudgetRow) : Nat→PackedRow :=
  rs.foldl (fun old r=>stageRow old r.q r.c) p

def GoodCap (r : BudgetRow) : Prop :=
  31≤r.q ∧ Nat.gcd r.q W=1 ∧ r.c≤1000*r.q ∧
  (∀ e∈[0,1,2,3],lowerAnnulus r.q r.c 1000 (2^52) e≤2^52)

theorem sourceOK_of_total (p : Nat→PackedRow) (xs : Sparse) (hRep : PackedRep p xs)
    (hMass : total xs<3*2^52) : ∀ n,SourceOK (p n) := by
  intro n
  refine ⟨(hRep n).1,(hRep n).2.1,?_,?_⟩
  · intro i hi
    rw [(hRep n).2.2.1 i hi]
    exact Nat.lt_of_le_of_lt (key_le_total xs _) hMass
  · intro s hs i hi
    rw [(hRep n).2.2.2 s hs i hi]
    exact Nat.lt_of_le_of_lt (key_le_total xs _) hMass

/-- All-stages semantic source law theorem, derived from the exact
one-stage result, actual valid map invariant, and the analytic
Euler mass proof. No array evaluated or trusted by this theorem. -/
theorem packedRun_equiv (p : Nat→PackedRow) (xs : Sparse) (rs : List BudgetRow) (z : Nat)
    (hRep : PackedRep p xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hZ : total xs≤z) (hEnd : eulerRun z rs<3*2^52)
    (hCap : ∀ r∈rs,GoodCap r) :
    PackedRep (packedRun p rs) (lawRun xs rs) := by
  induction rs generalizing p xs z with
  | nil=>exact hRep
  | cons r rs ih=>
    have hz : z<3*2^52 := Nat.lt_of_le_of_lt (eulerRun_ge z (r::rs)) hEnd
    have hOK:=sourceOK_of_total p xs hRep (Nat.lt_of_le_of_lt hZ hz)
    have hc:=hCap r (by simp)
    have hnext:=packed_step_equiv p xs r.q r.c hRep hU hV hOK hc.1 hc.2.1 hc.2.2.2
    unfold packedRun lawRun
    rw [List.foldl_cons,List.foldl_cons]
    apply ih (z:=EP273.External42Budget.nextEuler z r.q r.c)
    · exact hnext
    · exact extStep_unique _ _ _ _ _ _ _ _
    · exact extStep_valid xs r.q r.c hc.2.1 hV
    · exact total_sparse_euler xs 15015 240000 r.q r.c (2^52) 2048 z (by have hq:=hc.1; omega) hc.2.2.1 (by decide) hZ
    · exact hEnd
    · exact fun v hv=>hCap v (by simp [hv])

theorem annulus_bound (q c e : Nat) (hq : 1≤q) (hc : c≤1000*q)
    (he : e∈[0,1,2,3]) : lowerAnnulus q c 1000 (2^52) e≤2^52 := by
  have htotal:=annulus3_total q c 1000 hq hc
  have hh : annulus3 q c 1000 e≤annDen q 1000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h|h|h <;> subst e <;> omega
  have hden : 0<annDen q 1000 := by
    unfold annDen
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  unfold lowerAnnulus
  apply (Nat.div_le_iff_le_mul hden).2
  have hm:=Nat.mul_le_mul_left (2^52) hh
  omega

theorem actual_cap_test : EP273.External42Budget.allRows.all
    (fun r=>decide (31≤r.q ∧ Nat.gcd r.q W=1 ∧ r.c≤1000*r.q))=true := by decide

theorem actual_goodcap (r : BudgetRow) (h : r∈EP273.External42Budget.allRows) :
    GoodCap r := by
  have hc : 31≤r.q ∧ Nat.gcd r.q W=1 ∧ r.c≤1000*r.q :=
    of_decide_eq_true (List.all_eq_true.mp actual_cap_test r h)
  exact ⟨hc.1,hc.2.1,hc.2.2,fun e he=>annulus_bound r.q r.c e (by omega) hc.2.2 he⟩

/-- Final semantic theorem: exact packed recurrence agrees with the
literal original sparse E/D source map after every prefix of the
actual complete 162-stage schedule. -/
theorem all162_packed_equiv (k : Nat) :
    PackedRep (packedRun initialPacked (EP273.External42Budget.allRows.take k))
      (lawRun frozen31 (EP273.External42Budget.allRows.take k)) := by
  apply packedRun_equiv _ _ _ (2^52) initialPackedRep initialUnique initialValid (by decide)
  · have h:=eulerRun_prefix (2^52) k EP273.External42Budget.allRows
    rw [actual_euler_end] at h
    exact Nat.lt_of_le_of_lt h (by decide)
  · intro r hr
    exact actual_goodcap r (List.mem_of_mem_take hr)

#print axioms initialPackedRep
#print axioms packedRun_equiv
#print axioms actual_goodcap
#print axioms all162_packed_equiv
end EP273.External42PackedAllStages

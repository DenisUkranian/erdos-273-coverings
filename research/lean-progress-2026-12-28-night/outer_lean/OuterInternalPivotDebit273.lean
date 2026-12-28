import OuterFiberCounting273

namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

def pivotInternalEvents (L : LiteralEvents) (E H : List Nat) :=
  E.filter (fun e=>decide (pivotSupport L H e=[]))

def purePivotSpace (L : LiteralEvents) (H : List Nat) : ProductSpace :=
  ⟨H,L.realAtoms,L.space.weight⟩

def internalPivotMass (L : LiteralEvents) (H : List Nat) (e : Nat) :=
  mass (purePivotSpace L H) (fun x=>bInd (eventGate L e x))

theorem internal_support_subset (L : LiteralEvents) (H : List Nat) (e : Nat)
    (he : pivotSupport L H e=[]) : ∀ p∈L.support e,p∈H := by
  intro p hp
  apply Classical.byContradiction
  intro hn
  have hm : p∈pivotSupport L H e := by simp [pivotSupport,hp,hn]
  rw [he] at hm
  contradiction

theorem internal_pivot_gate_eq (L : LiteralEvents) (H : List Nat) (e : Nat)
    (x : Assignment) (he : pivotSupport L H e=[]) :
    pivotCompatible L H x e=eventGate L e x := by
  unfold pivotCompatible eventGate gateOver
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro ht p hp
    have h := ht p hp
    simpa [List.contains_iff_mem,internal_support_subset L H e he p hp] using h
  · intro ht p hp
    simp [ht p hp]

/-- If there is no genuine real pivot assignment avoiding the internal
events, those internal events cover the entire actual pure pivot
product. The ordinary union bound therefore charges at least its
whole mass. This is valid without any normalized pivot law, bounded
multiplicity or event independence. -/
theorem internal_impossible_union (L : LiteralEvents) (E H : List Nat)
    (hnd : H.Nodup)
    (Hfail : ¬ ∃ y : Assignment,(∀ p∈H,y p∈L.realAtoms p) ∧ pivotInternalSafe L E H y) :
    totalMass (purePivotSpace L H) H ≤
      nsum (internalPivotMass L H) (pivotInternalEvents L E H) := by
  classical
  let P:=purePivotSpace L H
  let I:=pivotInternalEvents L E H
  have hp : ∀ x, (∀ p∈P.coords,x p∈P.atoms p) →
      1≤nsum (fun e=>bInd (eventGate L e x)) I := by
    intro x hx
    have he : ∃ e∈I,eventGate L e x=true := by
      apply Classical.byContradiction
      intro hno
      apply Hfail
      refine ⟨x,hx,?_⟩
      intro e he0 he'
      have hmem : e∈I := by simp [I,pivotInternalEvents,he0,he']
      cases hloc:pivotCompatible L H x e with
      | false => rfl
      | true =>
        exact False.elim (hno ⟨e,hmem,(internal_pivot_gate_eq L H e x he').symm.trans hloc⟩)
    obtain ⟨e,he,hh⟩:=he
    have h:=nsum_term_le I (fun j=>bInd (eventGate L j x)) e he
    simpa [bInd,hh] using h
  have hm := mass_mono_valid P (fun _=>1)
    (fun x=>nsum (fun e=>bInd (eventGate L e x)) I) hnd hp
  have hc : mass P (fun _=>1)=totalMass P H := by
    unfold mass
    rw [expect_const,Nat.mul_one]
    rfl
  rw [hc] at hm
  unfold nsum at hm
  rw [mass_sum] at hm
  exact hm

/-- Internal failure costs a PURE deficit plus only the thresholded
excess of its internal rectangle union. All quantities are integer
numerators over a common positive denominator D. -/
theorem internal_failure_debit (D P V h : Nat)
    (hpure : D≤P+V) (hh : h≤D) :
    D-h≤P+(V-h) := by omega

/-- Distinct support groups may have different nonnegative thresholds.
The excess of their sum is bounded by the sum of individual excesses.
Thus no need to use an equal threshold on all ranks. -/
theorem grouped_excess (S : List Nat) (V h : Nat→Nat) :
    nsum V S-nsum h S ≤ nsum (fun e=>V e-h e) S := by
  induction S with
  | nil => simp [nsum]
  | cons e es ih =>
    simp only [nsum,List.map_cons,List.sum_cons] at *
    omega

/-- Heterogeneous support threshold consequence. The group upper
weights may be supported on arbitrary ranks and actual overlaps may
be counted inside each group to sharpen V. The only premise here is
the certified whole-group upper bound on internal union mass. -/
theorem grouped_internal_debit (D P : Nat) (S : List Nat) (V h : Nat→Nat)
    (hpure : D≤P+nsum V S) :
    D-nsum h S ≤ P+nsum (fun e=>V e-h e) S := by
  have h1 : D-nsum h S≤P+(nsum V S-nsum h S) := by omega
  exact Nat.le_trans h1 (Nat.add_le_add_left (grouped_excess S V h) _)

/-- If pivot failure is intrinsic, applying actual union caps and a
pure-product lower bound supplies the thresholded group inequality.
All arithmetic is on a single common scale. -/
theorem actual_grouped_internal_debit (L : LiteralEvents) (E H S : List Nat)
    (hnd : H.Nodup)
    (Hfail : ¬ ∃ y : Assignment,(∀ p∈H,y p∈L.realAtoms p) ∧ pivotInternalSafe L E H y)
    (D P : Nat) (V h : Nat→Nat)
    (hpure : D≤P+totalMass (purePivotSpace L H) H)
    (hupper : nsum (internalPivotMass L H) (pivotInternalEvents L E H)≤nsum V S) :
    D-nsum h S ≤ P+nsum (fun e=>V e-h e) S := by
  exact grouped_internal_debit D P S V h
    (Nat.le_trans hpure (Nat.add_le_add_left
      (Nat.le_trans (internal_impossible_union L E H hnd Hfail) hupper) P))

/-- The exact assignment of each internal label to one support
representative is a partition. No label can contribute to several
groups when applying heterogeneous group thresholds. -/
def supportGroupWeight (I : List Nat) (owner : Nat→Nat) (w : Nat→Nat) (s : Nat) :=
  nsum (fun e=>if owner e=s then w e else 0) I

theorem support_partition_weight (I S : List Nat) (owner w : Nat→Nat)
    (hnd : S.Nodup) (howner : ∀ e∈I,owner e∈S) :
    nsum (supportGroupWeight I owner w) S=nsum w I := by
  unfold supportGroupWeight
  rw [nsum_fubini]
  unfold nsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  change nsum (fun s=>if owner e=s then w e else 0) S=w e
  have hf : (fun s=>if owner e=s then w e else 0)=(fun s=>if s=owner e then w e else 0) := by
    funext s
    simp [eq_comm]
  rw [hf,nsum_single _ _ _ hnd,if_pos (howner e he)]

/-- Constructed support budgets: every representative carries its
exact original-support labels; thresholds can be different by rank.
The support-count condition and group caps remain numerical inputs,
but label partition and aggregate mass follow from exact Fubini. -/
theorem actual_partitioned_internal_debit (L : LiteralEvents) (E H S : List Nat)
    (hnd : H.Nodup) (hS:S.Nodup)
    (owner : Nat→Nat)
    (howner : ∀ e∈pivotInternalEvents L E H,owner e∈S)
    (hshape : ∀ e∈pivotInternalEvents L E H,L.support e=L.support (owner e))
    (Hfail : ¬ ∃ y : Assignment,(∀ p∈H,y p∈L.realAtoms p) ∧ pivotInternalSafe L E H y)
    (D P : Nat) (V h : Nat→Nat)
    (hpure : D≤P+totalMass (purePivotSpace L H) H)
    (hupper : ∀ s∈S,supportGroupWeight (pivotInternalEvents L E H) owner (internalPivotMass L H) s≤V s) :
    D-nsum h S ≤ P+nsum (fun s=>V s-h s) S := by
  apply actual_grouped_internal_debit L E H S hnd Hfail D P V h hpure
  rw [←support_partition_weight _ S owner _ hS howner]
  exact nsum_mono _ _ _ hupper

/-- Common-denominator union upper on individual pure-axis deficits.
Each coordinate may have a different positive denominator. Actual
pure cap mass is allowed to exceed one; clipping at one is implicit
in the proof, not an additional assumption. -/
def productDeficit (D M : Nat→Nat) : List Nat→Nat
  | []=>0
  | p::ps=>(D p-M p)*prod D ps + D p*productDeficit D M ps

theorem product_deficit_upper (D M : Nat→Nat) (ps : List Nat) :
    prod D ps≤prod M ps+productDeficit D M ps := by
  induction ps with
  | nil => simp [prod,productDeficit]
  | cons p ps ih =>
    let m:=min (D p) (M p)
    have hmD : m≤D p:=Nat.min_le_left _ _
    have hmM : m≤M p:=Nat.min_le_right _ _
    have he : D p=m+(D p-M p) := by
      unfold m
      by_cases h : D p≤M p
      · rw [Nat.min_eq_left h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
      · rw [Nat.min_eq_right (by omega),Nat.add_sub_of_le (by omega)]
    change D p*prod D ps≤M p*prod M ps+((D p-M p)*prod D ps+D p*productDeficit D M ps)
    calc
      _ = (m+(D p-M p))*prod D ps := congrArg (fun x=>x*prod D ps) he
      _ = m*prod D ps+(D p-M p)*prod D ps := Nat.add_mul _ _ _
      _ ≤ m*(prod M ps+productDeficit D M ps)+(D p-M p)*prod D ps :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = m*prod M ps+(m*productDeficit D M ps+(D p-M p)*prod D ps) := by
        simp only [Nat.mul_add]; ac_rfl
      _ ≤ M p*prod M ps+(D p*productDeficit D M ps+(D p-M p)*prod D ps) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hmM)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmD) _)
      _ = _ := by ac_rfl

/-- Actual pivot product lower mass is derived from the individual
pure masses rather than assuming a separately asserted lower bound. -/
theorem actual_pure_deficit_upper (L : LiteralEvents) (H : List Nat) (D : Nat→Nat) :
    prod D H ≤ productDeficit D (coordMass (purePivotSpace L H)) H+
      totalMass (purePivotSpace L H) H := by
  rw [Nat.add_comm]
  exact product_deficit_upper D (coordMass (purePivotSpace L H)) H

theorem partitioned_debit_from_pure_axes (L : LiteralEvents) (E H S : List Nat)
    (hnd : H.Nodup) (hS:S.Nodup)
    (owner : Nat→Nat)
    (howner : ∀ e∈pivotInternalEvents L E H,owner e∈S)
    (hshape : ∀ e∈pivotInternalEvents L E H,L.support e=L.support (owner e))
    (Hfail : ¬ ∃ y : Assignment,(∀ p∈H,y p∈L.realAtoms p) ∧ pivotInternalSafe L E H y)
    (D V h : Nat→Nat)
    (hupper : ∀ s∈S,supportGroupWeight (pivotInternalEvents L E H) owner (internalPivotMass L H) s≤V s) :
    prod D H-nsum h S ≤ productDeficit D (coordMass (purePivotSpace L H)) H+
      nsum (fun s=>V s-h s) S :=
  actual_partitioned_internal_debit L E H S hnd hS owner howner hshape Hfail
    (prod D H) (productDeficit D (coordMass (purePivotSpace L H)) H) V h
    (actual_pure_deficit_upper L H D) hupper

#print axioms product_deficit_upper
#print axioms partitioned_debit_from_pure_axes
#print axioms support_partition_weight
#print axioms actual_partitioned_internal_debit
#print axioms internal_impossible_union
#print axioms grouped_excess
#print axioms actual_grouped_internal_debit
end EP273.CliqueLLL

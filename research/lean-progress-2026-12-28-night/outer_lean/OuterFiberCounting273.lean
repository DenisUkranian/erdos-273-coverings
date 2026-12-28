import OuterVertexCoverFiber273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

def pairGrid (center leaf : List Nat) : List (Nat×Nat) :=
  center.flatMap (fun c=>leaf.map (fun a=>(c,a)))

theorem pairGrid_mem (center leaf : List Nat) (z : Nat×Nat) :
    z∈pairGrid center leaf ↔ z.1∈center ∧ z.2∈leaf := by
  unfold pairGrid
  constructor
  · intro h
    obtain ⟨c,hc,h⟩:=List.mem_flatMap.mp h
    obtain ⟨a,ha,he⟩:=List.mem_map.mp h
    rw [←he]
    exact ⟨hc,ha⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨z.1,h.1,List.mem_map.mpr ⟨z.2,h.2,Prod.eta z⟩⟩

theorem pairGrid_length (center leaf : List Nat) :
    (pairGrid center leaf).length = center.length*leaf.length := by
  induction center with
  | nil => simp [pairGrid]
  | cons c cs ih =>
    simp only [pairGrid,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    change leaf.length+(pairGrid cs leaf).length=(cs.length+1)*leaf.length
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem pairGrid_nodup (center leaf : List Nat) (hc : center.Nodup) (hl : leaf.Nodup) :
    (pairGrid center leaf).Nodup := by
  induction center with
  | nil => simp [pairGrid]
  | cons c cs ih =>
    have hn:=List.nodup_cons.mp hc
    change ((leaf.map (fun a=>(c,a)))++pairGrid cs leaf).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on leaf (fun a=>(c,a)) hl (fun a _ b _ h=>congrArg Prod.snd h),
      ih hn.2,?_⟩
    intro a ha b hb hab
    obtain ⟨r,_,hr⟩:=List.mem_map.mp ha
    have hh: b.1∈cs := ((pairGrid_mem cs leaf b).mp hb).1
    have he:c=b.1:=congrArg Prod.fst (hr.trans hab)
    exact hn.1 (by simpa [←he] using hh)

/-- First-power fiber completion count: if each selected center digit
and each allowed leaf digit is blocked by a literal singleton-pair
rectangle, then the number of distinct original labels must be at
least the product of the two set sizes. The argument permits arbitrary
duplication of projected rectangles among labels, but cannot count a
label twice for different digit pairs. -/
theorem first_power_fiber_label_count (center leaf E : List Nat)
    (decode : Nat→Nat×Nat) (hc : center.Nodup) (hl : leaf.Nodup)
    (hblock : ∀ c∈center,∀ a∈leaf,∃ e∈E,decode e=(c,a)) :
    center.length*leaf.length≤E.length := by
  classical
  let P:=pairGrid center leaf
  have hw : ∀ z∈P,∃ e∈E,decode e=z := by
    intro z hz
    have hh := (pairGrid_mem center leaf z).mp hz
    obtain ⟨e,he,heq⟩:=hblock z.1 hh.1 z.2 hh.2
    exact ⟨e,he,heq.trans (Prod.eta z)⟩
  let label : Nat×Nat→Nat := fun z=>if hz:z∈P then Classical.choose (hw z hz) else 0
  have hlabels : ∀ z∈P,label z∈E ∧ decode (label z)=z := by
    intro z hz
    simp only [label,dif_pos hz]
    exact Classical.choose_spec (hw z hz)
  have hnd : (P.map label).Nodup := nodup_map_on P label (pairGrid_nodup center leaf hc hl) (by
    intro a ha b hb he
    rw [←(hlabels a ha).2,←(hlabels b hb).2,he])
  have hsub : ∀ e∈P.map label,e∈E := by
    intro e he
    obtain ⟨z,hz,hr⟩:=List.mem_map.mp he
    rw [←hr]
    exact (hlabels z hz).1
  have hlen := nodup_subset_length (P.map label) E hnd hsub
  rw [List.length_map] at hlen
  change (pairGrid center leaf).length≤E.length at hlen
  rw [pairGrid_length] at hlen
  exact hlen

/-- An assignment of center digits to leaf blockers partitions them.
For each leaf the exact singleton rectangle requirement is at least
(number of assigned digits) × (number of its pure surviving atoms). -/
theorem assigned_fiber_count (center leaves : List Nat) (owner : Nat→Nat)
    (allowed labels : Nat→List Nat) (decode : Nat→Nat→Nat×Nat)
    (hc : center.Nodup) (ha : ∀ q∈leaves,(allowed q).Nodup)
    (howner : ∀ c∈center,owner c∈leaves)
    (hblock : ∀ c∈center,∀ a∈allowed (owner c),
      ∃ e∈labels (owner c),decode (owner c) e=(c,a)) :
    ∀ q∈leaves,(center.filter (fun c=>owner c==q)).length * (allowed q).length ≤
      (labels q).length := by
  intro q hq
  apply first_power_fiber_label_count _ _ _ (decode q) (hc.filter _) (ha q hq)
  intro c hmem a ha'
  have hh:=List.mem_filter.mp hmem
  have he : owner c=q := by simpa using hh.2
  rw [←he] at ha' ⊢
  exact hblock c hh.1 a ha'

/-- Denominator-cleared single-leaf excess charge. D is the denominator
of all atom/cap masses, V has denominator D², and h/D is the chosen
excess threshold. A blocking leaf must cover every assigned center
digit times every real leaf atom. For nonempty assignments delta≥w
(the common center-digit mass). -/
theorem leaf_excess_charge (D h w delta leaf V : Nat)
    (hh : h≤D) (hdelta : delta=0 ∨ w≤delta)
    (hrect : delta*leaf≤V) :
    delta*(D-h) ≤ delta*(D-leaf)+(V-h*w) := by
  rcases hdelta with hz|hw
  · simp [hz]
  · have hw' : h*w≤h*delta := Nat.mul_le_mul_left h hw
    have h1 : delta*(D-h)+delta*h=delta*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hh]
    have h2 : delta*D≤delta*(D-leaf)+delta*leaf := by
      by_cases hl:leaf≤D
      · rw [←Nat.mul_add,Nat.sub_add_cancel hl]
        exact Nat.le_refl _
      · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl)]
        exact Nat.mul_le_mul_left delta (by omega)
    have h3 : V≤(V-h*w)+h*w := by omega
    rw [Nat.mul_comm h delta] at hw'
    omega

/-- Sum the exact leaf inequalities when every surviving center digit
is assigned to a blocking leaf. The weighted excess is one thresholded
charge per leaf, not a linear sum of all mixed event weights. -/
theorem star_excess_necessary (qs : List Nat) (D h w center : Nat)
    (delta leaf V : Nat→Nat) (hh : h≤D)
    (hpart : nsum delta qs=center)
    (hdelta : ∀ q∈qs, delta q=0 ∨ w≤delta q)
    (hrect : ∀ q∈qs,delta q*leaf q≤V q) :
    D*(D-h) ≤ D*((D-center)+nsum (fun q=>D-leaf q) qs)+
      nsum (fun q=>V q-h*w) qs := by
  have hp : ∀ q∈qs,delta q≤center := by
    intro q hq
    rw [←hpart]
    exact nsum_term_le qs delta q hq
  have hm := nsum_mono (fun q=>delta q*(D-h))
    (fun q=>center*(D-leaf q)+(V q-h*w)) qs (fun q hq=>
      Nat.le_trans (leaf_excess_charge D h w (delta q) (leaf q) (V q) hh (hdelta q hq) (hrect q hq))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp q hq)) _))
  rw [nsum_mul,hpart,nsum_add,nsum_mul_left] at hm
  let s:=nsum (fun q=>D-leaf q) qs
  let e:=nsum (fun q=>V q-h*w) qs
  change center*(D-h)≤center*s+e at hm
  change D*(D-h)≤D*((D-center)+s)+e
  by_cases hfull : D-h≤s
  · exact Nat.le_trans (Nat.mul_le_mul_left D (by omega)) (Nat.le_add_right _ _)
  · have hs : s≤D-h := by omega
    have hdiv : center*(D-h-s)+center*s=center*(D-h) := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hs]
    have he : center*(D-h-s)≤e := by omega
    have hD : D*(D-h-s)+D*s=D*(D-h) := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hs]
    have hneed : D*(D-h-s)≤D*(D-center)+e := by
      by_cases hc:center≤D
      · have hd : D*(D-h-s)=(D-center)*(D-h-s)+center*(D-h-s) := by
          rw [←Nat.add_mul,Nat.sub_add_cancel hc]
        rw [hd]
        have hmul := Nat.mul_le_mul_left (D-center) (show D-h-s≤D from by omega)
        rw [Nat.mul_comm (D-center) D] at hmul
        omega
      · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : D≤center))
          (Nat.le_trans he (by omega))
    rw [Nat.mul_add]
    omega

#print axioms leaf_excess_charge
#print axioms star_excess_necessary
#print axioms first_power_fiber_label_count
#print axioms assigned_fiber_count
end EP273.CliqueLLL

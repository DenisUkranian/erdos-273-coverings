import External42BlockReplay
import PrefixAssembly
import PackedStageAuto

/-! Global represented-mass invariant for the exact external42 sparse
source law. This bound is derived from the fanout+rounding recurrence,
not from trusting supplied per-key or aggregate numerical weights. -/
namespace EP273.External42MassInvariant
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PrefixAssembly
open EP273.PackedStageSound
set_option autoImplicit false

theorem total_insert (rows : Sparse) (dest : PriorKey) (value : Nat) :
    total (insert dest value rows)=total rows+value := by
  induction rows with
  | nil=>by_cases h : value=0 <;> simp [External42Steps.insert,total,wt,h]
  | cons x xs ih=>
    by_cases h : x.1=dest
    · simp [External42Steps.insert,h,total,wt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp only [External42Steps.insert,h,if_false,total,wt]
      unfold total at ih
      rw [ih]
      omega

theorem total_sumRows (rows start : Sparse) :
    total (sumRows rows start)=total start+total rows := by
  induction rows generalizing start with
  | nil=>simp [sumRows,total,wt]
  | cons x xs ih=>
    unfold sumRows
    rw [List.foldl_cons]
    change total (sumRows xs (insert x.1 x.2 start))=_
    rw [ih,total_insert]
    simp [total,wt,Nat.add_assoc]

theorem total_extStep (rows : Sparse) (W cut q c d S K : Nat) :
    total (extStep rows W cut q c d S K)=total (contributions rows W cut q c d S K) := by
  unfold extStep
  rw [total_sumRows]
  simp [total,wt]

theorem source_round_den (q c d S e w : Nat) (hS : 0<S) :
    annDen q d*roundedProduct w (lowerAnnulus q c d S e) S≤w*annulus3 q c d e := by
  have h1:=floor_le (w*lowerAnnulus q c d S e) S
  have h2:=lowerAnnulus_sound q c d S e
  have h3:=Nat.mul_le_mul_left (annDen q d) h1
  have h4:=Nat.mul_le_mul_left w h2
  have h5 : S*(annDen q d*roundedProduct w (lowerAnnulus q c d S e) S)≤
      S*(w*annulus3 q c d e) := by
    unfold roundedProduct
    calc
      _ ≤ w*(annDen q d*lowerAnnulus q c d S e) := by
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h3
      _ ≤ _ := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h4
  exact Nat.le_of_mul_le_mul_left h5 hS

theorem wt_const {α : Type} (xs : List α) (a : Nat) :
    wt xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil=>simp [wt]
  | cons x xs ih=>simp [wt,ih,Nat.add_comm,Nat.add_assoc,Nat.add_mul]

theorem total_fanout_term (x : PriorKey×Nat) (W cut q c d S K e : Nat) (hS : 0<S) :
    annDen q d*wt
      (if x.1.N*(e+1)≤K then (List.range (e+1)).map (fun j=>
        (nextKey W cut q e j x.1,roundedProduct x.2 (lowerAnnulus q c d S e) S))
        else []) Prod.snd
       ≤ x.2*((e+1)*annulus3 q c d e) := by
  by_cases h : x.1.N*(e+1)≤K
  · rw [if_pos h,wt_map]
    change annDen q d*wt (List.range (e+1))
      (fun _=>roundedProduct x.2 (lowerAnnulus q c d S e) S)≤_
    rw [wt_const,List.length_range]
    have hh:=Nat.mul_le_mul_left (e+1) (source_round_den q c d S e x.2 hS)
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  · simp [h,wt]

theorem total_contrib_bound (rows : Sparse) (W cut q c d S K : Nat) (hS : 0<S) :
    annDen q d*total (contributions rows W cut q c d S K)≤total rows*moment3 q c d := by
  unfold total contributions
  rw [wt_flatMap]
  rw [←wt_mul_left]
  have hh : ∀ x∈rows,
      annDen q d*wt ([0,1,2,3].flatMap (fun e=>
        if x.1.N*(e+1)≤K then (List.range (e+1)).map (fun j=>
          (nextKey W cut q e j x.1,roundedProduct x.2 (lowerAnnulus q c d S e) S))
        else [])) Prod.snd≤x.2*moment3 q c d := by
    intro x hx
    rw [wt_flatMap,←wt_mul_left]
    have ht:=wt_mono [0,1,2,3] _ _ (fun e _=>total_fanout_term x W cut q c d S K e hS)
    have hm : wt [0,1,2,3] (fun e => (e+1)*annulus3 q c d e)=moment3 q c d := by
      unfold moment3
      simp [wt,Nat.add_assoc]
    rw [wt_mul_left [0,1,2,3] (fun e=>(e+1)*annulus3 q c d e) x.2,hm] at ht
    exact ht
  have ht:=wt_mono rows _ _ hh
  rw [←Nat.mul_comm (moment3 q c d),←wt_mul_left]
  simpa [Nat.mul_comm] using ht

theorem total_sparse_euler (rows : Sparse) (W cut q c S K Z : Nat)
    (hq : 1<q) (hc : c≤1000*q) (hS : 0<S) (hZ : total rows≤Z) :
    total (extStep rows W cut q c 1000 S K)≤EP273.External42Budget.nextEuler Z q c := by
  let T:=total (extStep rows W cut q c 1000 S K)
  let G:=1000*(q-1)
  have hM : annDen q 1000*T≤total rows*moment3 q c 1000 := by
    dsimp [T]
    rw [total_extStep]
    exact total_contrib_bound rows W cut q c 1000 S K hS
  have h1:=Nat.mul_le_mul_left (q-1) hM
  have h2:=Nat.mul_le_mul_left (total rows) (moment3_le_euler q c 1000 hq hc)
  have h3 : (q*q*q)*(G*T)≤(q*q*q)*(total rows*(G+c)) := by
    unfold annDen at h1
    dsimp [G]
    exact Nat.le_trans
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1)
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2)
  have hql : 0<q := by omega
  have h4:=Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos (Nat.mul_pos hql hql) hql)
  have h5:=Nat.mul_le_mul_right (G+c) hZ
  have h6:=EP273.External42Budget.nextEuler_upper 1 (Z) Z 1 q c hq (by simp)
  have h7 : G*T≤G*(EP273.External42Budget.nextEuler Z q c) := by
    calc
      _ ≤ total rows*(G+c) := h4
      _ ≤ Z*(G+c) := h5
      _ ≤ _ := by simpa [G,Nat.mul_comm] using h6
  exact Nat.le_of_mul_le_mul_left h7 (Nat.mul_pos (by decide) (by omega))

theorem key_le_total (rows : Sparse) (k : PriorKey) : weight rows k≤total rows := by
  apply wt_mono
  intro x hx
  by_cases h : x.1=k <;> simp [h]

abbrev BudgetRow := EP273.External42Budget.Row

def lawRun (rows : Sparse) (schedule : List BudgetRow) : Sparse :=
  schedule.foldl (fun xs r=>extStep xs 15015 240000 r.q r.c 1000 (2^52) 2048) rows

def eulerRun (z : Nat) (schedule : List BudgetRow) : Nat :=
  schedule.foldl (fun a r=>EP273.External42Budget.nextEuler a r.q r.c) z

theorem lawRun_total (rows : Sparse) (schedule : List BudgetRow) (z : Nat)
    (hz : total rows≤z)
    (h : ∀ r∈schedule,1<r.q ∧ r.c≤1000*r.q) :
    total (lawRun rows schedule)≤eulerRun z schedule := by
  induction schedule generalizing rows z with
  | nil=>exact hz
  | cons r rs ih=>
    unfold lawRun eulerRun
    simp only [List.foldl_cons]
    apply ih
    · exact total_sparse_euler rows 15015 240000 r.q r.c (2^52) 2048 z
        (h r (by simp)).1 (h r (by simp)).2 (by decide) hz
    · exact fun t ht=>h t (by simp [ht])

theorem eulerRun_ge (z : Nat) (rs : List BudgetRow) : z≤eulerRun z rs := by
  induction rs generalizing z with
  | nil=>exact Nat.le_refl _
  | cons r rs ih=>
    unfold eulerRun
    rw [List.foldl_cons]
    apply Nat.le_trans _ (ih _)
    unfold EP273.External42Budget.nextEuler
    omega

theorem eulerRun_prefix (z k : Nat) (rs : List BudgetRow) :
    eulerRun z (rs.take k)≤eulerRun z rs := by
  have hh:=eulerRun_ge (eulerRun z (rs.take k)) (rs.drop k)
  unfold eulerRun at hh ⊢
  rwa [←List.foldl_append,List.take_append_drop] at hh

theorem actual_cap_range : EP273.External42Budget.allRows.all
    (fun r=>decide (1<r.q ∧ r.c≤1000*r.q))=true := by decide

theorem eulerRun_proj (z : EP273.External42Budget.State) (rs : List BudgetRow) :
    eulerRun z.Zup rs=(rs.foldl EP273.External42Budget.advance z).Zup := by
  induction rs generalizing z with
  | nil=>rfl
  | cons r rs ih=>
    unfold eulerRun
    simp only [List.foldl_cons]
    exact ih (EP273.External42Budget.advance z r)

theorem actual_euler_end : eulerRun (2^52) EP273.External42Budget.allRows=
    10811515766491871 := by
  change eulerRun EP273.External42Budget.init.Zup _=_
  rw [eulerRun_proj]
  exact EP273.External42Budget.exact_Zup

/-- Every key of every mathematically defined original source state is
strictly below 3 SP. It follows from the source recurrence itself and
the concrete 162-prime cap schedule, even without checking all the
materialized source rows. -/
theorem actual_source_mass_bound (k : Nat) (key : PriorKey) :
    weight (lawRun frozen31 (EP273.External42Budget.allRows.take k)) key<3*2^52 := by
  have hz : total frozen31≤2^52 := by decide
  have hcap : ∀ r∈EP273.External42Budget.allRows.take k,
      1<r.q ∧ r.c≤1000*r.q := by
    intro r hr
    have hm:=List.mem_of_mem_take hr
    exact of_decide_eq_true (List.all_eq_true.mp actual_cap_range r hm)
  have h1:=lawRun_total frozen31 _ (2^52) hz hcap
  have h2:=eulerRun_prefix (2^52) k EP273.External42Budget.allRows
  rw [actual_euler_end] at h2
  have h3:=key_le_total (lawRun frozen31 (EP273.External42Budget.allRows.take k)) key
  exact Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans h1 h2)) (by decide)

#print axioms lawRun_total
#print axioms actual_cap_range
#print axioms actual_euler_end
#print axioms actual_source_mass_bound
#print axioms source_round_den
#print axioms total_contrib_bound
#print axioms total_sparse_euler
#print axioms key_le_total
end EP273.External42MassInvariant

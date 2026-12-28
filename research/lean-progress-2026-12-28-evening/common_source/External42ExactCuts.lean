import External42BucketReindex

/-! Exact E task 'reverse(cuts), prefix sum, upper_bound' arithmetic.
Duplicates of a threshold are deliberately included, not collapsed.
This checker computes the original sparse hinge sum without
assuming the C++ sortedness assertion or nonnegative subtraction. -/
namespace EP273.External42ExactCuts
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixAssembly
open EP273.PrefixStepReplay
open EP273.PackedStageSound
open EP273.External42Buckets
open EP273.External42BucketReindex
open EP273.PackedFrameCertificate
open EP273.External42SourceMap
open EP273.External42ReindexD
open EP273.External42Steps
open EP273.External42MassInvariant
open EP273.External42BucketSource
set_option autoImplicit false

abbrev Atom := Nat×Nat

def cutRows (q c : Nat) (xs : List Atom) : List HingeRow :=
  (xs.map (fun x=>exactLine q c x.1 x.2)).reverse

theorem threshold_antitone (q c N M : Nat) (hN : 0<N) (hNM : N≤M) (hc : 0<c) :
    threshold q c M≤threshold q c N := by
  unfold threshold
  have hh:=Nat.div_le_div_left (a:=(c-1000)*q)
    (Nat.mul_le_mul_left c hNM) (Nat.mul_pos hc hN)
  omega

theorem cutRows_sorted (q c : Nat) (xs : List Atom)
    (hc : 0<c) (hN : ∀ x∈xs,0<x.1)
    (hSort : xs.Pairwise (fun x y=>x.1≤y.1)) :
    (cutRows q c xs).Pairwise (fun x y=>x.k≤y.k) := by
  unfold cutRows
  rw [List.pairwise_reverse,List.pairwise_map]
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.pairwise_cons] at hSort ⊢
    refine ⟨?_,ih (fun y hy=>hN y (by simp [hy])) hSort.2⟩
    intro y hy
    exact threshold_antitone _ _ _ _ (hN x (by simp)) (hSort.1 _ hy) hc

theorem takeWhile_active (rows : List HingeRow) (h : Nat)
    (hSort : rows.Pairwise (fun x y=>x.k≤y.k)) :
    rows.takeWhile (fun r=>decide (r.k≤h))=activeRows rows h := by
  induction rows with
  | nil=>rfl
  | cons r rs ih=>
    rw [List.pairwise_cons] at hSort
    unfold activeRows
    by_cases hk : r.k≤h
    · simp only [List.takeWhile_cons,List.filter_cons,hk,decide_true,if_true]
      rw [ih hSort.2]
      rfl
    · have ht : ∀ z∈rs,¬z.k≤h := fun z hz hz' => hk (Nat.le_trans (hSort.1 z hz) hz')
      rw [List.takeWhile_cons,List.filter_cons,if_neg (by simpa using hk),if_neg (by simpa using hk)]
      symm
      exact List.filter_eq_nil_iff.mpr (fun x hx=>by simpa using ht x hx)

def cumulativeCuts (rows : List HingeRow) (a b : Nat) : List HingeRow :=
  match rows with
  | []=>[]
  | r::rs=>⟨r.k,a+r.sl,b+r.it⟩::cumulativeCuts rs (a+r.sl) (b+r.it)

/-- The mathematical upper_bound result: take the final row of the
entire prefix satisfying k≤h, not first matching k. -/
def lookupCut (rows : List HingeRow) (h : Nat) : Option HingeRow :=
  (rows.takeWhile (fun r=>decide (r.k≤h))).getLast?

theorem cumulative_active_last (rows : List HingeRow) (a b h : Nat) :
    let pref:=rows.takeWhile (fun r=>decide (r.k≤h))
    ((lookupCut (cumulativeCuts rows a b) h).map (fun r=>(r.sl,r.it))).getD (a,b)=
      (a+wt pref HingeRow.sl,b+wt pref HingeRow.it) := by
  induction rows generalizing a b with
  | nil=>rfl
  | cons r rs ih=>
    by_cases hk : r.k≤h
    · simp only [lookupCut,cumulativeCuts,List.takeWhile_cons,hk,decide_true,if_true,wt]
      have hrec:=ih (a+r.sl) (b+r.it)
      unfold lookupCut at hrec
      generalize he : (cumulativeCuts rs (a+r.sl) (b+r.it)).takeWhile
        (fun r=>decide (r.k≤h))=tail at *
      cases tail with
      | nil=>
        simp only [List.getLast?_nil,Option.map_none,Option.getD_none] at hrec
        simp only [List.getLast?_singleton,Option.map_some,Option.getD_some]
        simpa [Nat.add_assoc] using hrec
      | cons z zs=>
        simp only [List.getLast?_cons_cons] 
        simpa [Nat.add_assoc] using hrec
    · simp [lookupCut,cumulativeCuts,List.takeWhile_cons,hk,wt]

def exactOneValue (q c h : Nat) (xs : List Atom) : Nat :=
  match lookupCut (cumulativeCuts (cutRows q c xs) 0 0) h with
  | none=>0
  | some r=>h*r.sl-r.it

/-- End-to-end arithmetic of the source exactOne, including the
subtraction guard, thresholds with equality, and reverse N order. -/
theorem exactOneValue_exact (q c h : Nat) (xs : List Atom)
    (hq : 0<q) (hc : 0<c) (hN : ∀ x∈xs,0<x.1)
    (hSort : xs.Pairwise (fun x y=>x.1≤y.1)) :
    exactOneValue q c h xs=wt (cutRows q c xs) (fun z=>lineValue z h) := by
  have hSort' := cutRows_sorted q c xs hc hN hSort
  have hh:=cumulative_active_last (cutRows q c xs) 0 0 h
  dsimp only at hh
  rw [takeWhile_active _ _ hSort'] at hh
  have hActive : ∀ z∈cutRows q c xs,z.k≤h→z.it≤h*z.sl := by
    intro z hz hk
    unfold cutRows at hz
    rw [List.mem_reverse] at hz
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hz
    rw [←he] at hk ⊢
    exact exactLine_active q c x.1 x.2 h hq hc (hN x hx) hk
  unfold lineValue
  rw [←groupedHinge_exact _ h hActive]
  unfold groupedHinge exactOneValue
  cases he : lookupCut (cumulativeCuts (cutRows q c xs) 0 0) h with
  | none=>
    rw [he] at hh
    change (0,0)=(0+wt (activeRows (cutRows q c xs) h) HingeRow.sl,0+wt (activeRows (cutRows q c xs) h) HingeRow.it) at hh
    have ha:=congrArg Prod.fst hh
    have hb:=congrArg Prod.snd hh
    simp only [Nat.zero_add] at ha hb
    rw [←ha,←hb]
    simp
  | some z=>
    rw [he] at hh
    change (z.sl,z.it)=(0+wt (activeRows (cutRows q c xs) h) HingeRow.sl,0+wt (activeRows (cutRows q c xs) h) HingeRow.it) at hh
    have ha:=congrArg Prod.fst hh
    have hb:=congrArg Prod.snd hh
    simp only [Nat.zero_add] at ha hb
    change h*z.sl-z.it=_
    rw [ha,hb]


theorem wt_reverse_local {α : Type} (xs : List α) (f : α→Nat) :
    wt xs.reverse f=wt xs f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.reverse_cons,wt_append_local,ih,wt,Nat.add_comm]

/-- The task's N list in exact source order; zero weights may be
included because their rounded slopes and intercepts vanish. -/
def taskRows (xs : Sparse) (v : Nat) : List Atom :=
  ns.map (fun N=>(N,weight xs ⟨N,.exact v⟩))

theorem taskRows_sorted (xs : Sparse) (v : Nat) :
    (taskRows xs v).Pairwise (fun x y=>x.1≤y.1) := by
  unfold taskRows
  rw [List.pairwise_map]
  change ns.Pairwise (fun x y=>x≤y)
  decide

theorem taskRows_positive (xs : Sparse) (v : Nat) :
    ∀ x∈taskRows xs v,0<x.1 := by
  intro x hx
  obtain ⟨N,hN,he⟩:=List.mem_map.mp hx
  rw [←he]
  exact (ns_bounds _ hN).1

theorem exactLine_zero (q c N h : Nat) : lineValue (exactLine q c N 0) h=0 := by
  unfold lineValue exactLine
  dsimp only
  split <;> simp [ceilDiv]

/-- The complete exact task is the sum over the actual sparse E keys
of that v. This theorem proves the source's grouping by v, including
the full support of all represented N. -/
theorem exact_task_raw (xs : Sparse) (q c h v : Nat)
    (hq : 0<q) (hc : 0<c) (hU : Unique xs) (hNS : NSupport xs) :
    exactOneValue q c h (taskRows xs v)=
      wt xs (fun x=>if x.1.v=.exact v then lineValue (exactLine q c x.1.N x.2) h else 0) := by
  rw [exactOneValue_exact q c h _ hq hc (taskRows_positive xs v) (taskRows_sorted xs v)]
  unfold cutRows taskRows
  rw [wt_reverse_local,wt_map,wt_map]
  let f:=fun (N w : Nat)=>lineValue (exactLine q c N w) h
  change wt ns (fun N=>f N (weight xs ⟨N,.exact v⟩))=_
  have he : wt ns (fun N=>f N (weight xs ⟨N,.exact v⟩))=
      wt ns (fun N=>wt xs (fun x=>if x.1=⟨N,.exact v⟩ then f N x.2 else 0)) := by
    apply wt_congr
    intro N hN
    exact (unique_round_lookup xs ⟨N,.exact v⟩ (f N) hU (exactLine_zero q c N h)).symm
  rw [he,wt_swap]
  apply wt_congr
  intro x hx
  by_cases hv : x.1.v=.exact v
  · rw [if_pos hv]
    have he : ∀ N∈ns,(if x.1=⟨N,.exact v⟩ then f N x.2 else 0)=
      (if N=x.1.N then f x.1.N x.2 else 0) := by
      intro N hN
      by_cases hn : N=x.1.N
      · subst N
        have hx' : x.1=⟨x.1.N,.exact v⟩ := by rw [←hv]
        rw [if_pos hx',if_pos rfl]
      · rw [if_neg (fun he=>hn (congrArg PriorKey.N he).symm),if_neg hn]
    rw [wt_congr _ _ _ he]
    exact wt_one_key _ _ _ ns_nodup (hNS x hx)
  · rw [if_neg hv]
    apply Eq.trans (b:=wt ns (fun _=>0)) _ (wt_zero _)
    apply wt_congr
    intro N hN
    exact if_neg (fun he=>hv (congrArg PriorKey.v he))

theorem actual_exact_task_raw (k : Nat) (hk : k<EP273.External42Budget.allRows.length)
    (h v : Nat) :
    let r:=EP273.External42Budget.allRows[k]
    let xs:=lawRun frozen31 (EP273.External42Budget.allRows.take k)
    exactOneValue r.q r.c h (taskRows xs v)=
      wt xs (fun x=>if x.1.v=.exact v then lineValue (exactLine r.q r.c x.1.N x.2) h else 0) := by
  let r:=EP273.External42Budget.allRows[k]
  have hr:r∈EP273.External42Budget.allRows:=List.getElem_mem _
  have hb:=actual_bucket_bounds r hr
  have hs:=actual_law_invariants k
  exact exact_task_raw _ _ _ _ _ (Nat.lt_of_lt_of_le (by decide : 0<31) hb.1) hb.2.2.1 hs.1 hs.2.2

#print axioms cutRows_sorted
#print axioms takeWhile_active
#print axioms cumulative_active_last
#print axioms exactOneValue_exact
#print axioms exact_task_raw
#print axioms actual_exact_task_raw
end EP273.External42ExactCuts

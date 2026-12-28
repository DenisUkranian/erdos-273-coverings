import External42Steps

/-! Block decomposition of a complete concrete source state. All
sameRows equalities compare both supports and exact aggregated weights;
partitioning by N avoids an expensive global quadratic equality. -/
namespace EP273.External42BlockReplay
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem weight_zero (xs : Sparse) (k : PriorKey)
    (h : ∀ x∈xs,x.1≠k) : weight xs k=0 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    unfold weight at *
    simp only [wt,if_neg (h x (by simp)),Nat.zero_add]
    exact ih (fun y hy=>h y (by simp [hy]))

theorem sameRows_sound (xs ys : Sparse) (h : sameRows xs ys=true) :
    ∀ k,weight xs k=weight ys k := by
  intro k
  unfold sameRows at h
  obtain ⟨hx,hy⟩:=Bool.and_eq_true_iff.mp h
  by_cases e : ∃ x∈xs,x.1=k
  · obtain ⟨x,hm,he⟩:=e
    have hh : weight ys x.1=weight xs x.1 :=
      of_decide_eq_true (List.all_eq_true.mp hx x hm)
    rw [he] at hh
    exact hh.symm
  · by_cases f : ∃ y∈ys,y.1=k
    · obtain ⟨y,hm,he⟩:=f
      have hh : weight xs y.1=weight ys y.1 :=
        of_decide_eq_true (List.all_eq_true.mp hy y hm)
      rw [he] at hh
      exact hh
    · rw [weight_zero xs k (fun x hm he=>e ⟨x,hm,he⟩),
        weight_zero ys k (fun y hm he=>f ⟨y,hm,he⟩)]

def filterN (rows : Sparse) (N : Nat) : Sparse :=
  rows.filter (fun x=>decide (x.1.N=N))

theorem weight_filterN (rows : Sparse) (k : PriorKey) :
    weight (filterN rows k.N) k=weight rows k := by
  induction rows with
  | nil=>rfl
  | cons x xs ih=>
    unfold filterN
    rw [List.filter_cons]
    by_cases h : x.1.N=k.N
    · simp only [h,decide_true,if_true,weight,wt]
      unfold filterN weight at ih
      rw [ih]
    · simp only [h,decide_false,if_false]
      change weight (filterN xs k.N) k=weight (x::xs) k
      rw [ih]
      have he : x.1≠k := fun h'=>h (congrArg PriorKey.N h')
      simp [weight,wt,he]

def extBlock (rows : Sparse) (W cut q c d S K N : Nat) : Sparse :=
  sumRows (filterN (contributions rows W cut q c d S K) N) []

theorem extBlock_weight (rows : Sparse) (W cut q c d S K : Nat) (key : PriorKey) :
    weight (extBlock rows W cut q c d S K key.N) key=
      weight (extStep rows W cut q c d S K) key := by
  unfold extBlock
  rw [weight_sumRows,weight_filterN,extStep_weight]
  simp [weight,wt]

/-- Exact whole-state semantics from an independently witnessed support
list and checked per-N blocks. No uncovered destination key is assumed
zero: the two explicit support premises prove zero off all blocks. -/
theorem partition_replay (terms expected : Sparse) (ns : List Nat)
    (hT : ∀ x∈terms,x.1.N∈ns) (hE : ∀ x∈expected,x.1.N∈ns)
    (h : ∀ N∈ns,sameRows (sumRows (filterN terms N) [])
      (filterN expected N)=true) :
    ∀ k,weight (sumRows terms []) k=weight expected k := by
  intro k
  by_cases hn : k.N∈ns
  · have hh := sameRows_sound _ _ (h k.N hn) k
    rw [weight_sumRows,weight_filterN,weight_filterN] at hh
    rw [weight_sumRows]
    exact hh
  · rw [weight_sumRows,
      weight_zero terms k (fun x hx he=>hn (he ▸ hT x hx)),
      weight_zero expected k (fun x hx he=>hn (he ▸ hE x hx))]
    rfl

#print axioms sameRows_sound
#print axioms weight_filterN
#print axioms extBlock_weight
#print axioms partition_replay
end EP273.External42BlockReplay

import PackedStageScalar

/-! Sparse map invariants and finite reindexing of complete original
source fanout. No duplicate key can be rounded independently because
the executable accumulator is proven to preserve unique keys. -/
namespace EP273.External42SourceMap
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PrefixAssembly
open EP273.PackedStageSound
open EP273.External42PackedBridge
open EP273.External42MassInvariant
set_option autoImplicit false

def Unique (xs : Sparse) : Prop := (xs.map Prod.fst).Nodup

theorem insert_key_mem (xs : Sparse) (dest k : PriorKey) (w : Nat)
    (h : k∈(External42Steps.insert dest w xs).map Prod.fst) :
    k=dest ∨ k∈xs.map Prod.fst := by
  induction xs with
  | nil=>
    by_cases hw : w=0 <;> simp [External42Steps.insert,hw] at h
    exact Or.inl h
  | cons x xs ih=>
    by_cases he : x.1=dest
    · simp [External42Steps.insert,he] at h ⊢
      exact h
    · simp only [External42Steps.insert,if_neg he,List.map_cons,List.mem_cons] at h ⊢
      rcases h with h|h
      · exact Or.inr (Or.inl h)
      · rcases ih h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem insert_unique (xs : Sparse) (dest : PriorKey) (w : Nat) (h : Unique xs) :
    Unique (External42Steps.insert dest w xs) := by
  induction xs with
  | nil=>by_cases hw:w=0 <;> simp [Unique,External42Steps.insert,hw]
  | cons x xs ih=>
    unfold Unique at h ⊢
    simp only [List.map_cons,List.nodup_cons] at h
    by_cases he : x.1=dest
    · simp only [External42Steps.insert,if_pos he,List.map_cons,List.nodup_cons]
      rw [←he]
      exact h
    · simp only [External42Steps.insert,if_neg he,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih h.2⟩
      intro hk
      rcases insert_key_mem xs dest x.1 w hk with hk|hk
      · exact he hk
      · exact h.1 hk

theorem sumRows_unique (xs start : Sparse) (h : Unique start) :
    Unique (sumRows xs start) := by
  induction xs generalizing start with
  | nil=>exact h
  | cons x xs ih=>
    unfold sumRows
    rw [List.foldl_cons]
    exact ih _ (insert_unique start x.1 x.2 h)

theorem extStep_unique (xs : Sparse) (W cut q c d S K : Nat) :
    Unique (extStep xs W cut q c d S K) := sumRows_unique _ _ (by simp [Unique])

theorem insert_valid (xs : Sparse) (dest : PriorKey) (w : Nat)
    (h : ∀ x∈xs,KeyValid x.1) (hd : KeyValid dest) :
    ∀ x∈External42Steps.insert dest w xs,KeyValid x.1 := by
  intro x hx
  have hm : x.1∈(External42Steps.insert dest w xs).map Prod.fst :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  rcases insert_key_mem xs dest x.1 w hm with he|hm
  · rwa [he]
  · obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    rw [←he]
    exact h y hy

theorem sumRows_valid (xs start : Sparse)
    (h : ∀ x∈xs,KeyValid x.1) (hs : ∀ x∈start,KeyValid x.1) :
    ∀ x∈sumRows xs start,KeyValid x.1 := by
  induction xs generalizing start with
  | nil=>exact hs
  | cons x xs ih=>
    unfold sumRows
    rw [List.foldl_cons]
    exact ih _ (fun y hy=>h y (by simp [hy])) (insert_valid start x.1 x.2 hs (h x (by simp)))

theorem extStep_valid (xs : Sparse) (q c : Nat)
    (hu : Nat.gcd q EP273.CRTWheelPacked.W=1)
    (h : ∀ x∈xs,KeyValid x.1) :
    ∀ x∈extStep xs 15015 240000 q c 1000 (2^52) 2048,KeyValid x.1 := by
  unfold extStep
  apply sumRows_valid
  · intro y hy
    unfold contributions at hy
    obtain ⟨x,hx,he⟩:=List.mem_flatMap.mp hy
    obtain ⟨e,_,he⟩:=List.mem_flatMap.mp he
    by_cases hN : x.1.N*(e+1)≤2048
    · rw [if_pos hN] at he
      obtain ⟨j,hj,hh⟩:=List.mem_map.mp he
      rw [←hh]
      exact nextKey_valid x.1 q e j (h x hx) hu hN
    · rw [if_neg hN] at he
      simp at he
  · simp

theorem weight_invalid (xs : Sparse) (key : PriorKey)
    (h : ∀ x∈xs,KeyValid x.1) (hk : ¬KeyValid key) : weight xs key=0 :=
  EP273.External42BlockReplay.weight_zero xs key
    (fun x hx he=>hk (he ▸ h x hx))

/-- Unique-key map implies rounding an existing source key's weight is
exactly the single matching source-row round, including absent keys. -/
theorem unique_round_lookup (xs : Sparse) (key : PriorKey) (f : Nat→Nat)
    (h : Unique xs) (h0 : f 0=0) :
    wt xs (fun x=>if x.1=key then f x.2 else 0)=f (weight xs key) := by
  induction xs with
  | nil=>exact h0.symm
  | cons x xs ih=>
    unfold Unique at h
    simp only [List.map_cons,List.nodup_cons] at h
    unfold weight
    simp only [wt]
    by_cases he : x.1=key
    · rw [if_pos he,if_pos he]
      have hz : weight xs key=0 :=
        EP273.External42BlockReplay.weight_zero xs key (by
          intro y hy hh
          apply h.1
          rw [he,←hh]
          exact List.mem_map.mpr ⟨y,hy,rfl⟩)
      have hh := ih h.2
      rw [hz,h0] at hh
      unfold weight at hz
      rw [hh,hz]
      simp
    · rw [if_neg he,if_neg he,Nat.zero_add,Nat.zero_add]
      exact ih h.2

theorem wt_swap {α β : Type} (xs : List α) (ys : List β) (F : α→β→Nat) :
    wt xs (fun x=>wt ys (fun y=>F x y))=wt ys (fun y=>wt xs (fun x=>F x y)) := by
  induction xs with
  | nil=>simp [wt,wt_zero]
  | cons x xs ih=>
    rw [show wt (x::xs) (fun x=>wt ys (fun y=>F x y))=
        wt ys (fun y=>F x y)+wt xs (fun x=>wt ys (fun y=>F x y)) from rfl,ih]
    rw [←wt_add]
    rfl

def rawAtom (xs : Sparse) (dest : PriorKey) (q c e j : Nat) : Nat :=
  wt xs (fun x=>if nextKey 15015 240000 q e j x.1=dest then
    roundedProduct x.2 (lowerAnnulus q c 1000 (2^52) e) (2^52) else 0)

theorem step_raw_atoms (xs : Sparse) (dest : PriorKey) (q c : Nat) :
    weight (extStep xs 15015 240000 q c 1000 (2^52) 2048) dest=
      if dest.N≤2048 then wt [0,1,2,3] (fun e=>wt (List.range (e+1))
        (fun j=>rawAtom xs dest q c e j)) else 0 := by
  rw [extStep_weight]
  unfold weight contributions
  rw [wt_flatMap]
  have h : ∀ x∈xs,
      wt ([0,1,2,3].flatMap (fun e=>
        if x.1.N*(e+1)≤2048 then (List.range (e+1)).map (fun j=>
          (nextKey 15015 240000 q e j x.1,roundedProduct x.2
            (lowerAnnulus q c 1000 (2^52) e) (2^52))) else []))
        (fun y=>if y.1=dest then y.2 else 0)=
       if dest.N≤2048 then wt [0,1,2,3] (fun e=>wt (List.range (e+1))
        (fun j=>if nextKey 15015 240000 q e j x.1=dest then
          roundedProduct x.2 (lowerAnnulus q c 1000 (2^52) e) (2^52) else 0)) else 0 := by
    intro x hx
    rw [wt_flatMap]
    by_cases hd : dest.N≤2048
    · rw [if_pos hd]
      apply wt_congr
      intro e he
      by_cases hn : x.1.N*(e+1)≤2048
      · rw [if_pos hn,wt_map]
      · rw [if_neg hn]
        symm
        have hh : ∀ j∈List.range (e+1), (if nextKey 15015 240000 q e j x.1=dest then
            roundedProduct x.2 (lowerAnnulus q c 1000 (2^52) e) (2^52) else 0)=0 := by
          intro j hj
          have hz : nextKey 15015 240000 q e j x.1≠dest := by
            intro h
            have h':=congrArg PriorKey.N h
            change x.1.N*(e+1)=dest.N at h'
            exact hn (by rw [h']; exact hd)
          rw [if_neg hz]
        rw [wt_congr _ _ _ hh,wt_zero]
        rfl
    · rw [if_neg hd]
      have hzero : ∀ e∈[0,1,2,3],
          wt (if x.1.N*(e+1)≤2048 then (List.range (e+1)).map (fun j=>
            (nextKey 15015 240000 q e j x.1,roundedProduct x.2
              (lowerAnnulus q c 1000 (2^52) e) (2^52))) else [])
            (fun y=>if y.1=dest then y.2 else 0)=0 := by
        intro e he
        by_cases hn : x.1.N*(e+1)≤2048
        · rw [if_pos hn,wt_map]
          apply Eq.trans (wt_congr _ _ (fun _=>0) (by
            intro j hj
            have hz : nextKey 15015 240000 q e j x.1≠dest := by
              intro h
              have h':=congrArg PriorKey.N h
              change x.1.N*(e+1)=dest.N at h'
              exact hd (by rw [←h']; exact hn)
            rw [if_neg hz])) (wt_zero _)
        · rw [if_neg hn]
          rfl
      rw [wt_congr _ _ _ hzero,wt_zero]
  rw [wt_congr _ _ _ h]
  by_cases hd : dest.N≤2048
  · simp only [if_pos hd]
    rw [wt_swap]
    apply wt_congr
    intro e he
    rw [wt_swap]
    rfl
  · simp [hd,wt_zero]

#print axioms insert_unique
#print axioms extStep_unique
#print axioms extStep_valid
#print axioms unique_round_lookup
#print axioms step_raw_atoms
end EP273.External42SourceMap

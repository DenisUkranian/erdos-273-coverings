import Hall
namespace EP273.Marriage
set_option maxHeartbeats 2000000

/-- A nonempty set of slots can account for every job touching it. -/
theorem partialAssignment (e : Edge) (s : Slots) (j : List Nat) (ns : s.Nodup)
    (nj : j.Nodup) (pos : 0<s.length)
    (active : ∀ x ∈ s, ∃ m ∈ j, e x m = true)
    (few : (near e s j).length ≤ s.length) :
    ∃ t : Slots, t.Nodup ∧ t ⊆ s ∧ 0<t.length ∧ ∃ f : Slot → Nat,
      (∀ x ∈ t, e x (f x) = true) ∧ ∀ m ∈ near e t j, m ∈ t.map f := by
  induction hs : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases has : ∃ t : Slots, t.Nodup ∧ t ⊆ s ∧ 0<t.length ∧ t.length<n ∧
        (near e t j).length ≤ t.length
    · obtain ⟨t,nt,sub,pt,lt,eq⟩ := has
      obtain ⟨u,nu,su,hu,mm⟩ := ih _ lt t nt pt (fun x hx => active x (sub hx)) eq rfl
      exact ⟨u,nu,fun _ h => sub (su h),hu,mm⟩
    have high (t : Slots) (nt : t.Nodup) (sub : t ⊆ s) (pt : 0<t.length) (lt : t.length<n) :
        t.length < (near e t j).length :=
      Nat.lt_of_not_ge (fun z => has ⟨t,nt,sub,pt,lt,z⟩)
    have enough : s.length ≤ (near e s j).length := by
      cases s with
      | nil => simp
      | cons x t =>
        by_cases z : t=[]
        · obtain ⟨m,hm,g⟩ := active x (by simp)
          have a : m ∈ near e (x::t) j := memNear.mpr ⟨hm,x,by simp,g⟩
          simpa [z] using lenSub [m] _ (by simp) (by simpa using a : ∀ i ∈ [m], i ∈ near e (x::t) j)
        · have h := high t (List.nodup_cons.mp ns).2 (fun _ h => List.mem_cons_of_mem _ h)
            (List.length_pos_iff.mpr z) (by simp at hs;omega)
          refine Nat.le_trans h (lenSub _ _ (nj.sublist List.filter_sublist) ?_)
          intro m hm
          obtain ⟨mj,y,hy,g⟩ := memNear.mp hm
          exact memNear.mpr ⟨mj,y,List.mem_cons_of_mem _ hy,g⟩
    have he : Eligible e s j := by
      intro t nt sub
      by_cases z : t=[]
      · simp [z]
      have le := leSize _ _ nt sub
      by_cases lt : t.length < n
      · exact Nat.le_of_lt (high t nt sub (List.length_pos_iff.mpr z) lt)
      have g := splitSize s t ns nt sub
      have none : apart s t = [] := List.length_eq_zero_iff.mp (by omega)
      have back : s ⊆ t := by
        intro x hx
        by_cases k : x ∈ t
        · exact k
        have h : x ∈ apart s t := memApart.mpr ⟨hx,k⟩
        simp [none] at h
      refine Nat.le_trans le (Nat.le_trans enough (lenSub _ _ (nj.sublist List.filter_sublist) ?_))
      intro m hm
      obtain ⟨mj,y,hy,h⟩ := memNear.mp hm
      exact memNear.mpr ⟨mj,y,back hy,h⟩
    obtain ⟨f,hf,inj⟩ := hall e s j ns nj he
    refine ⟨s,ns,fun _ h => h,pos,f,fun x hx => (hf x hx).2,?_⟩
    intro m hm
    by_cases g : m ∈ s.map f
    · exact g
    have le : (m::s.map f).length ≤ (near e s j).length := by
      apply lenSub _ _ (List.nodup_cons.mpr ⟨g,ndMap _ ns inj⟩)
      intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact hm
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact memNear.mpr ⟨(hf x hx).1,x,hx,(hf x hx).2⟩
    rw [List.length_cons,List.length_map] at le
    omega
end EP273.Marriage

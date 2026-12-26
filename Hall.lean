import Basics

/-! A finite marriage lemma with a local alternative, for lists of distinct slots. -/
namespace EP273.Marriage
set_option maxHeartbeats 3000000
abbrev Slot := Nat × Nat
abbrev Edge := Slot → Nat → Bool
abbrev Slots := List Slot

def near (e : Edge) (s : Slots) (j : List Nat) :=
  j.filter (fun m => s.any (fun x => e x m))

theorem memNear {e : Edge} {s : Slots} {j : List Nat} {m : Nat} :
    m ∈ near e s j ↔ m ∈ j ∧ ∃ x ∈ s, e x m = true := by
  simp [near]

theorem leSize (s t : Slots) (nd : s.Nodup) (sub : s ⊆ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub (by simp : a ∈ a::l))
    obtain ⟨na,hl⟩ := List.nodup_cons.mp nd
    have g : l ⊆ u ++ v := by
      intro b hb
      have := sub (by simp [hb] : b ∈ a::l)
      have h : b ≠ a := by rintro rfl; contradiction
      simpa [h] using this
    have h := ih _ hl g
    simp only [List.length_cons,List.length_append] at *
    omega

def apart {α : Type} [DecidableEq α] (a b : List α) :=
  a.filter fun x => decide (x ∉ b)

@[simp] theorem memApart {α : Type} [DecidableEq α] {x : α} {a b : List α} :
    x ∈ apart a b ↔ x ∈ a ∧ x ∉ b := by simp [apart]

theorem splitSize (s t : Slots) (a : s.Nodup) (b : t.Nodup) (sub : t ⊆ s) :
    s.length = t.length + (apart s t).length := by
  have el : (t ++ apart s t).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨b,a.sublist List.filter_sublist,fun x hx y hy g => (memApart.mp hy).2 (g ▸ hx)⟩
  have u := leSize _ s el (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact sub h
    · exact (memApart.mp h).1)
  have v := leSize _ (t ++ apart s t) a (by
    intro x hx
    by_cases g : x ∈ t <;> simp [g,hx])
  rw [List.length_append] at u v
  omega

def Eligible (e : Edge) (s : Slots) (j : List Nat) :=
  ∀ t : Slots, t.Nodup → t ⊆ s → t.length ≤ (near e t j).length

def Matched (e : Edge) (s : Slots) (j : List Nat) :=
  ∃ f : Slot → Nat, (∀ x ∈ s, f x ∈ j ∧ e x (f x) = true) ∧
    ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y

theorem hall (e : Edge) (s : Slots) (j : List Nat) (ns : s.Nodup)
    (nj : j.Nodup) (h : Eligible e s j) : Matched e s j := by
  induction hlen : s.length using Nat.strongRecOn generalizing s j with
  | ind n ih =>
    by_cases z : s=[]
    · subst s; exact ⟨fun _ => 0, by simp⟩
    by_cases has : ∃ t : Slots, t.Nodup ∧ t ⊆ s ∧ 0<t.length ∧ t.length<n ∧
        t.length = (near e t j).length
    · obtain ⟨t,nt,sub,pt,lt,eq⟩ := has
      let a := near e t j
      let b := apart j a
      let r := apart s t
      have na : a.Nodup := nj.sublist List.filter_sublist
      have nr : r.Nodup := ns.sublist List.filter_sublist
      have nb : b.Nodup := nj.sublist List.filter_sublist
      have tr : r.length < n := by
        have g : s.length = t.length+r.length := splitSize s t ns nt sub
        omega
      have ht : Eligible e t a := by
        intro u nu su
        refine Nat.le_trans (h u nu (fun _ g => sub (su g))) ?_
        apply lenSub _ _ (nj.sublist List.filter_sublist)
        intro m hm
        obtain ⟨mj,x,hx,hxm⟩ := memNear.mp hm
        exact memNear.mpr ⟨memNear.mpr ⟨mj,x,su hx,hxm⟩,x,hx,hxm⟩
      have hr : Eligible e r b := by
        intro u nu su
        have nod : (t++u).Nodup := by
          apply List.pairwise_append.mpr
          exact ⟨nt,nu,fun x hx y hy g => (memApart.mp (su hy)).2 (g ▸ hx)⟩
        have ub : (t++u) ⊆ s := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact sub h1
          · exact (memApart.mp (su h1)).1
        have g : (t++u).length ≤ (a++near e u b).length := by
          refine Nat.le_trans (h _ nod ub) ?_
          apply lenSub _ _ (nj.sublist List.filter_sublist)
          intro m hm
          apply List.mem_append.mpr
          by_cases ma : m ∈ a
          · exact .inl ma
          obtain ⟨mj,x,hx,hxm⟩ := memNear.mp hm
          rcases List.mem_append.mp hx with xt|xu
          · exact (ma (memNear.mpr ⟨mj,x,xt,hxm⟩)).elim
          · exact .inr (memNear.mpr ⟨memApart.mpr ⟨mj,ma⟩,x,xu,hxm⟩)
        change t.length = a.length at eq
        rw [List.length_append,List.length_append] at g
        omega
      obtain ⟨f,hf,inj⟩ := ih _ lt t a nt na ht rfl
      obtain ⟨g,hg,inj'⟩ := ih _ tr r b nr nb hr rfl
      refine ⟨fun x => if x ∈ t then f x else g x,?_,?_⟩
      · intro x hx
        by_cases xt : x ∈ t
        · simp only [if_pos xt]
          exact ⟨(memNear.mp (hf x xt).1).1,(hf x xt).2⟩
        · simp only [if_neg xt]
          have w := hg x (memApart.mpr ⟨hx,xt⟩)
          exact ⟨(memApart.mp w.1).1,w.2⟩
      · intro x hx y hy eq
        by_cases xt : x ∈ t <;> by_cases yt : y ∈ t <;> simp only [xt,yt,ite_true,ite_false] at eq
        · exact inj x xt y yt eq
        · exact ((memApart.mp (hg y (memApart.mpr ⟨hy,yt⟩)).1).2 (eq ▸ (hf x xt).1)).elim
        · exact ((memApart.mp (hg x (memApart.mpr ⟨hx,xt⟩)).1).2 (eq.symm ▸ (hf y yt).1)).elim
        · exact inj' x (memApart.mpr ⟨hx,xt⟩) y (memApart.mpr ⟨hy,yt⟩) eq
    · cases s with
      | nil => contradiction
      | cons x r =>
        obtain ⟨nx,nr⟩ := List.nodup_cons.mp ns
        have one := h [x] (by simp) (by simp)
        obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by simpa using one))
        obtain ⟨mj,y,hy,hit⟩ := memNear.mp hm
        have : y=x := by simpa using hy
        subst y
        let b := apart j [m]
        have nb : b.Nodup := nj.sublist List.filter_sublist
        have tr : r.length < n := by simp at hlen;omega
        have hr : Eligible e r b := by
          intro t nt st
          by_cases zz : t=[]
          · simp [zz]
          have sub : t ⊆ x::r := fun a ha => List.mem_cons_of_mem x (st ha)
          have pt := List.length_pos_iff.mpr zz
          have lt := Nat.lt_of_le_of_lt (leSize _ _ nt st) tr
          have neq : t.length ≠ (near e t j).length :=
            fun f => has ⟨t,nt,sub,pt,lt,f⟩
          have hle := h t nt sub
          have g : (near e t j).length ≤ (m::near e t b).length := by
            apply lenSub _ _ (nj.sublist List.filter_sublist)
            intro i hi
            obtain ⟨ij,w,hw,wi⟩ := memNear.mp hi
            by_cases eq : i=m
            · simp [eq]
            exact List.mem_cons_of_mem _ (memNear.mpr ⟨memApart.mpr ⟨ij,by simp [eq]⟩,w,hw,wi⟩)
          rw [List.length_cons] at g
          omega
        obtain ⟨f,hf,inj⟩ := ih _ tr r b nr nb hr rfl
        have out (i : Slot) (hi : i ∈ r) : i ≠ x ∧ f i ≠ m := by
          have ht := (memApart.mp (hf i hi).1).2
          exact ⟨by rintro rfl; contradiction,by simpa using ht⟩
        refine ⟨fun i => if i=x then m else f i,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|ir
          · simpa using And.intro mj hit
          · simp only [if_neg (out i ir).1]
            exact ⟨(memApart.mp (hf i ir).1).1,(hf i ir).2⟩
        · intro i hi k hk eq
          rcases List.mem_cons.mp hi with rfl|ir <;> rcases List.mem_cons.mp hk with rfl|kr
          · rfl
          · simp [(out k kr).1,Ne.symm (out k kr).2] at eq
          · simp [(out i ir).1,(out i ir).2] at eq
          · exact inj i ir k kr (by simpa [(out k kr).1,(out i ir).1] using eq)
end EP273.Marriage

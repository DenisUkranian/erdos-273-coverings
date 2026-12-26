import Std
/-! Elementary counting. No external dependencies. -/
namespace EP273
def wt (xs : List Nat) (f : Nat → Nat) : Nat :=
  match xs with
  | [] => 0
  | a::s => f a + wt s f

theorem wtApp (s t : List Nat) (f : Nat → Nat) :
    wt (s ++ t) f = wt s f + wt t f := by
  induction s with
  | nil => simp [wt]
  | cons a s ih => simp [wt,ih,Nat.add_assoc]

theorem wtSub (f : Nat → Nat) (l r : List Nat) (h : l.Nodup)
    (sub : ∀ a ∈ l, a ∈ r) : wt l f ≤ wt r f := by
  induction l generalizing r with
  | nil => simp [wt]
  | cons a s ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub a (by simp))
    obtain ⟨ex,nd⟩ := List.nodup_cons.mp h
    have hj : ∀ b ∈ s, b ∈ u ++ v := by
      intro b hb
      have g := sub b (by simp [hb])
      simp only [List.mem_append,List.mem_cons] at *
      rcases g with g|g|g
      · exact .inl g
      · subst b; contradiction
      · exact .inr g
    have hi := ih _ nd hj
    rw [wtApp] at hi
    rw [wtApp,wt,wt]
    omega

theorem lenSub (l r : List Nat) (h : l.Nodup) (sub : ∀ a ∈ l, a ∈ r) :
    l.length ≤ r.length := by
  have e (s : List Nat) : wt s (fun _ => 1) = s.length := by
    induction s <;> simp_all [wt,Nat.add_comm]
  simpa only [e] using wtSub (fun _ => 1) l r h sub

theorem ndMap {α β : Type} {xs : List α} (f : α → β) (h : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a s ih =>
    obtain ⟨hs,ht⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro bad
      obtain ⟨b,hb,e⟩ := List.mem_map.mp bad
      have := inj b (by simp [hb]) a (by simp) e
      exact hs (this ▸ hb)
    · exact ih ht (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))

def box {α β : Type} (s : List α) (t : List β) : List (α × β) :=
  s.flatMap fun i => t.map fun j => (i,j)

@[simp] theorem inBox {α β : Type} {s : List α} {t : List β} {i : α} {j : β} :
    (i,j) ∈ box s t ↔ i ∈ s ∧ j ∈ t := by simp [box]

@[simp] theorem lenBox {α β : Type} (s : List α) (t : List β) :
    (box s t).length = s.length * t.length := by
  induction s with
  | nil => simp [box]
  | cons a s ih =>
    change ((t.map (fun j => (a,j))) ++ box s t).length = _
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem ndBox {α β : Type} {s : List α} {t : List β} (hs : s.Nodup) (ht : t.Nodup) :
    (box s t).Nodup := by
  induction s with
  | nil => simp [box]
  | cons a s ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hs
    change List.Pairwise (· ≠ ·) ((t.map (fun j => (a,j))) ++ box s t)
    apply List.pairwise_append.mpr
    refine ⟨ndMap _ ht (by simp), ih hd, ?_⟩
    rintro p hp q hq rfl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact hn (inBox.mp hq).1

def free (s : List Nat) (p : Nat → Bool) := s.filter (fun i => !(p i))

theorem del (s : List Nat) (p : Nat → Bool) :
    s.length ≤ (free s p).length + (s.filter p).length := by
  induction s with
  | nil => simp [free]
  | cons a s ih =>
    unfold free at *
    cases e : p a <;> simp [List.filter_cons,e] <;> omega

theorem del' (n : Nat) (s : List Nat) (p : Nat → Bool)
    (h : s.Nodup) (sub : ∀ x ∈ s, x < n) :
    s.length ≤ (free s p).length + ((List.range n).filter p).length := by
  apply Nat.le_trans (del s p)
  apply Nat.add_le_add_left
  apply lenSub _ _ (h.sublist List.filter_sublist)
  intro x hx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (sub x (List.mem_filter.mp hx).1),
    (List.mem_filter.mp hx).2⟩
end EP273

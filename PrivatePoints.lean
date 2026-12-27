import Ranks

/-! Make every movable smooth class necessary within the smooth part.
The whole union can only increase and the protected labels keep their residues. -/
namespace EP273
set_option autoImplicit false

def avoids (a : RS) (s : List Nat) (x : Nat) : Prop :=
  ∀ m ∈ s, x%m ≠ a m%m

theorem awayIff (a : RS) (s : List Nat) (x : Nat) : away a s x = true ↔ avoids a s x := by
  simp [away,avoids]

def improves (a b : RS) (s fixed : List Nat) : Prop :=
  (∀ n, n ∉ s ∨ n ∈ fixed → b n=a n) ∧ ∀ x, avoids b s x → avoids a s x

def uniqueAt (a : RS) (s : List Nat) (m x : Nat) : Prop :=
  x%m = a m%m ∧ ∀ n ∈ s, x%n=a n%n → n=m

theorem smaller (a b : RS) (s : List Nat) (N x : Nat)
    (better : ∀ y, avoids b s y → avoids a s y)
    (lt : x<N) (old : avoids a s x) (new : ¬avoids b s x) :
    missed b s N < missed a s N := by
  let v := (List.range N).filter (away a s)
  have z : (List.range N).filter (away b s) = v.filter (away b s) := by
    unfold v
    rw [List.filter_filter]
    apply congrArg (fun f => (List.range N).filter f)
    funext y
    cases h : away b s y with
    | false => simp
    | true =>
      have g := (awayIff a s y).mpr (better y ((awayIff _ _ _).mp h))
      simp [g]
  unfold missed
  rw [z]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,List.mem_filter.mpr
    ⟨List.mem_range.mpr lt,(awayIff _ _ _).mpr old⟩,fun h => new ((awayIff _ _ _).mp h)⟩

theorem raiseClass (a : RS) (s fixed : List Nat) (N : Nat) (miss : 0<missed a s N)
    (m : Nat) (hm : m ∈ s) (freeM : m ∉ fixed) (bad : ¬∃ x, uniqueAt a s m x) :
    ∃ b : RS, improves a b s fixed ∧ missed b s N < missed a s N := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp miss)
  obtain ⟨lt,old⟩ := List.mem_filter.mp hx
  let b : RS := fun n => if n=m then x else a n
  have better (y : Nat) (h : avoids b s y) : avoids a s y := by
    intro n hn g
    by_cases w : n=m
    · subst n
      apply bad
      refine ⟨y,g,?_⟩
      intro i hi e
      by_cases k : i=m
      · exact k
      · exact (h i hi (by simpa [b,k] using e)).elim
    · exact h n hn (by simpa [b,w] using g)
  refine ⟨b,⟨?_,better⟩,smaller a b s N x better (List.mem_range.mp lt)
    ((awayIff _ _ _).mp old) (fun h => h m hm (by simp [b]))⟩
  intro n h
  by_cases e : n=m
  · subst n
    exact (h.elim (fun k => k hm) freeM).elim
  · simp [b,e]

theorem allPrivate (a : RS) (s fixed : List Nat) (nd : s.Nodup)
    (ok : ∀ m ∈ s, eligible m ∧ smooth m) :
    ∃ b : RS, improves a b s fixed ∧ ∀ m ∈ s, m ∉ fixed → ∃ x, uniqueAt b s m x := by
  obtain ⟨k,pos,dv⟩ := shared s (by
    intro m h
    have := (ok m h).1.1
    omega)
  have d (m : Nat) (h : m ∈ s) : m ∣ size k :=
    Nat.dvd_trans (dv m h) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  generalize eq : missed a s (size k) = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases h : ∀ m ∈ s, m ∉ fixed → ∃ x, uniqueAt a s m x
    · exact ⟨a,⟨fun _ _ => rfl,fun _ t => t⟩,h⟩
    simp only [Classical.not_forall,not_imp] at h
    obtain ⟨m,hm,freeM,bad⟩ := h
    have g := seven s a nd ok k pos d
    obtain ⟨b,best,lt⟩ := raiseClass a s fixed (size k) (by omega) m hm freeM bad
    obtain ⟨c,endC,privateC⟩ := ih _ (Nat.lt_of_lt_of_eq lt eq) b rfl
    exact ⟨c,⟨fun i t => (endC.1 i t).trans (best.1 i t),
      fun x t => best.2 x (endC.2 x t)⟩,privateC⟩


theorem improves.retain {a b : RS} {s fixed : List Nat} (h : improves a b s fixed)
    (extra : List Nat) (cv : covers a (s ++ extra)) : covers b (s ++ extra) := by
  intro x
  obtain ⟨m,hm,eq⟩ := cv x
  by_cases u : m ∈ s
  · have g : ¬avoids b s x := fun w => h.2 x w m u eq
    simp only [avoids,Classical.not_forall,not_imp,ne_eq] at g
    obtain ⟨n,hn,e⟩ := g
    exact ⟨n,List.mem_append_left _ hn,Classical.byContradiction e⟩
  · exact ⟨m,hm,by rw [h.1 m (Or.inl u)]; exact eq⟩

theorem privateReduction (a : Nat → Int) (s fixed extra : List Nat) (nd : s.Nodup)
    (ok : ∀ m ∈ s, eligible m ∧ smooth m) (cv : coversZ a (s ++ extra)) :
    ∃ b : RS, covers b (s ++ extra) ∧
      (∀ m, m ∉ s ∨ m ∈ fixed → b m=(a m % (m : Int)).toNat) ∧
      ∀ m ∈ s, m ∉ fixed → ∃ x, ∀ t : List Nat, t ⊆ s → m ∈ t → uniqueAt b t m x := by
  obtain ⟨b,h,priv⟩ := allPrivate (fun m => (a m % (m : Int)).toNat) s fixed nd ok
  refine ⟨b,h.retain extra (restrictNat a _ cv),h.1,?_⟩
  intro m hm k
  obtain ⟨x,u,v⟩ := priv m hm k
  exact ⟨x,fun _ sub _ => ⟨u,fun n hn => v n (sub hn)⟩⟩

end EP273

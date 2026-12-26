import Tail
namespace EP273.Marriage

theorem cancelPrime {p b i : Nat} (hp : prime p) (hb : ¬ p ∣ b)
    (h : p ∣ b*i) : p ∣ i := by
  have g : p.gcd b = 1 := by
    have pos := Nat.gcd_pos_of_pos_left b (by have := hp.1; omega : 0<p)
    by_cases t : 1 < p.gcd b
    · have eq := hp.2 _ t (Nat.gcd_dvd_left p b)
      have w := Nat.gcd_dvd_right p b
      rw [eq] at w
      contradiction
    · omega
  have d := Nat.dvd_gcd (Nat.dvd_mul_right p i) h
  rwa [Nat.gcd_mul_right,g,Nat.one_mul] at d

theorem progression {p b : Nat} (hp : prime p) (hb : ¬ p ∣ b)
    (x : Nat) (forbidden : List Nat) (few : forbidden.length < p) :
    ∃ y, y%p ∉ forbidden ∧ ∀ m, m ∣ b → y%m=x%m := by
  let f := fun i => (x+b*i)%p
  have inj (i j : Nat) (hi : i < p) (h : f i = f j) : i ≤ j := by
    have dv : p ∣ (x+b*i)-(x+b*j) := by
      have d (n : Nat) : f n + p*((x+b*n)/p) = x+b*n := Nat.mod_add_div _ _
      conv => rhs; lhs; rw [←d i]
      conv => rhs; rhs; rw [←d j]
      rw [h,Nat.add_sub_add_left]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    rw [Nat.add_sub_add_left,← Nat.mul_sub] at dv
    have g := cancelPrime hp hb dv
    by_cases d : i ≤ j
    · exact d
    have := Nat.le_of_dvd (by omega : 0<i-j) g
    omega
  have nd := ndMap f (List.nodup_range (n:=p)) (by
    intro i hi j hj eq
    exact Nat.le_antisymm (inj i j (List.mem_range.mp hi) eq)
      (inj j i (List.mem_range.mp hj) eq.symm))
  by_cases all : ∀ a ∈ (List.range p).map f, a ∈ forbidden
  · have le := lenSub _ _ nd all
    rw [List.length_map,List.length_range] at le
    omega
  · simp only [Classical.not_forall] at all
    obtain ⟨a,ha,g⟩ := all
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨x+b*i,g,?_⟩
    intro m hm
    obtain ⟨k,rfl⟩ := hm
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem multiple {p : Nat} (hp : prime p) (mods : List Nat)
    (avoid : ∀ m ∈ mods, ¬ p ∣ m) : ∃ b, (¬ p ∣ b) ∧ ∀ m ∈ mods, m ∣ b := by
  induction mods with
  | nil =>
    refine ⟨1,?_,by simp⟩
    intro h
    have := Nat.le_of_dvd (by decide : 0<1) h
    have := hp.1
    omega
  | cons m l ih =>
    obtain ⟨b,hb,h⟩ := ih (fun i hi => avoid i (by simp [hi]))
    refine ⟨m*b,fun d => hb (cancelPrime hp (avoid m (by simp)) d),?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hl
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (h k hl) (Nat.dvd_mul_left _ _)

/-- Move independently on selected prime coordinates, preserving every untargeted modulus. -/
theorem move (x : Nat) (j qs : List Nat) (nd : qs.Nodup)
    (pr : ∀ p ∈ qs, prime p) (safe : ∀ p ∈ qs, ∀ m ∈ j, ¬ p ∣ m)
    (ban : Nat → List Nat) (few : ∀ p ∈ qs, (ban p).length < p) :
    ∃ y, (∀ p ∈ qs, y%p ∉ ban p) ∧ ∀ m ∈ j, y%m=x%m := by
  induction qs with
  | nil => exact ⟨x,by simp⟩
  | cons p t ih =>
    obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz,ok⟩ := ih nt (fun i h => pr i (by simp [h]))
      (fun i h => safe i (by simp [h])) (fun i h => few i (by simp [h]))
    have hp := pr p (by simp)
    obtain ⟨b,hb,h⟩ := multiple hp (j++t) (by
      intro m hm
      rcases List.mem_append.mp hm with g|g
      · exact safe p (by simp) m g
      · intro d
        have e := (pr m (by simp [g])).2 p hp.1 d
        exact no (e.symm ▸ g))
    obtain ⟨y,hy,stay⟩ := progression hp hb z (ban p) (few p (by simp))
    refine ⟨y,?_,fun m hm => (stay m (h m (List.mem_append_left _ hm))).trans (ok m hm)⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|ht
    · exact hy
    · rw [stay q (h q (List.mem_append_right _ ht))]
      exact hz q ht
end EP273.Marriage

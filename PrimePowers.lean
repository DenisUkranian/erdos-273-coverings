import Reduction

/-! A local incidence inequality for any collection of prime powers.
The support of a digit is the set of moduli divisible by that power. -/
namespace EP273.Marriage.Digits
set_option maxHeartbeats 3500000
set_option autoImplicit false

def power (b : Nat → Nat) (d : Nat) : Prop := prime (b d) ∧ ∃ e : Nat, d = (b d)^(e+1)

theorem splitPower {p : Nat} (e m : Nat) (no : ¬p^(e+1) ∣ m) :
    ∃ u, ¬p ∣ u ∧ m ∣ p^e*u := by
  induction e generalizing m with
  | zero => exact ⟨m, by simpa using no, by simp⟩
  | succ e ih =>
    by_cases dv : p ∣ m
    · obtain ⟨i,rfl⟩ := dv
      have v : ¬p^(e+1) ∣ i := by
        intro h
        apply no
        rw [Nat.pow_succ p (e+1),Nat.mul_comm]
        exact Nat.mul_dvd_mul_left p h
      obtain ⟨u,nu,w⟩ := ih i v
      refine ⟨u,nu,?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (p^e), Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left p w
    · exact ⟨m,dv,Nat.dvd_mul_left _ _⟩

theorem common {p : Nat} (hp : prime p) (e : Nat) (j : List Nat)
    (safe : ∀ m ∈ j, ¬p^(e+1) ∣ m) : ∃ u, ¬p ∣ u ∧ ∀ m ∈ j, m ∣ p^e*u := by
  induction j with
  | nil =>
    refine ⟨1,?_,by simp⟩
    intro h
    have := Nat.le_of_dvd (by decide : 0<1) h
    have := hp.1
    omega
  | cons a j ih =>
    obtain ⟨v,hv,w⟩ := splitPower e a (safe a (by simp))
    obtain ⟨u,hu,g⟩ := ih (fun m hm => safe m (by simp [hm]))
    refine ⟨v*u,fun h => hu (cancelPrime hp hv h),?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|ht
    · rw [← Nat.mul_assoc]
      exact Nat.dvd_trans w (Nat.dvd_mul_right _ _)
    · rw [Nat.mul_comm v u,← Nat.mul_assoc]
      exact Nat.dvd_trans (g m ht) (Nat.dvd_mul_right _ _)

theorem run {p u : Nat} (e : Nat) (hp : prime p) (hb : ¬ p ∣ u)
    (x : Nat) (forbidden : List Nat) (few : forbidden.length < p) :
    ∃ y, y%(p^(e+1)) ∉ forbidden ∧ ∀ m, m ∣ p^e*u → y%m=x%m := by
  let b := p^e*u
  let d := p^(e+1)
  let f := fun i => (x+b*i)%d
  have inj (i j : Nat) (hi : i < p) (h : f i = f j) : i ≤ j := by
    have dv : d ∣ (x+b*i)-(x+b*j) := by
      have t (n : Nat) : f n + d*((x+b*n)/d) = x+b*n := Nat.mod_add_div _ _
      conv => rhs; lhs; rw [←t i]
      conv => rhs; rhs; rw [←t j]
      rw [h,Nat.add_sub_add_left]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    rw [Nat.add_sub_add_left,← Nat.mul_sub] at dv
    change p^(e+1) ∣ p^e*u*(i-j) at dv
    rw [Nat.pow_succ,Nat.mul_assoc] at dv
    have pp := hp.1
    have g := cancelPrime hp hb (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega : 0<p)) dv)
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
    change m ∣ b at hm
    obtain ⟨k,hk⟩ := hm
    rw [hk]
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]


theorem movePower (x : Nat) (j qs : List Nat) (b : Nat → Nat)
    (pr : ∀ d ∈ qs, power b d) (safe : ∀ d ∈ qs, ∀ m ∈ j, ¬d ∣ m)
    (ban : Nat → List Nat) (few : ∀ d ∈ qs, (ban d).length < b d) :
    ∃ y, (∀ d ∈ qs, y%d ∉ ban d) ∧ ∀ m ∈ j, y%m=x%m := by
  have pos (d : Nat) (hd : d ∈ qs) : 0<d := by
    obtain ⟨p,e,h⟩ := pr d hd
    have := p.1
    exact h.symm ▸ (Nat.pow_pos (by omega : 0<b d) : 0<b d^(e+1))
  have go (n : Nat) : ∃ y, (∀ d ∈ qs, d≤n → y%d ∉ ban d) ∧ ∀ m ∈ j, y%m=x%m := by
    induction n with
    | zero => exact ⟨x,fun d hd le => False.elim ((Nat.not_le.mpr (pos d hd)) le),by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,stay⟩ := ih
      by_cases mem : n+1 ∈ qs
      · obtain ⟨hp,e,eq⟩ := pr (n+1) mem
        let prev := qs.filter (fun d => decide (d≤n))
        obtain ⟨u,hu,h⟩ := common hp e (j++prev) (by
          intro m hm
          rw [← eq]
          rcases List.mem_append.mp hm with g|g
          · exact safe _ mem m g
          · obtain ⟨w,t⟩ := List.mem_filter.mp g
            have := of_decide_eq_true t
            intro v
            have := Nat.le_of_dvd (pos _ w) v
            omega)
        obtain ⟨y,hy,fix⟩ := run e hp hu z (ban (n+1)) (few _ mem)
        refine ⟨y,?_,fun m hm => (fix m (h _ (List.mem_append_left _ hm))).trans (stay m hm)⟩
        intro d hd le
        by_cases k : d=n+1
        · subst d
          rwa [←eq] at hy
        have p : d≤n := by omega
        have r : d ∈ prev := List.mem_filter.mpr ⟨hd,decide_eq_true p⟩
        rw [fix d (h d (List.mem_append_right _ r))]
        exact hz _ hd p
      · refine ⟨z,?_,stay⟩
        intro d hd le
        have : d ≠ n+1 := by intro e; exact mem (e ▸ hd)
        exact hz _ hd (by omega)
  have bound : ∃ n : Nat, ∀ d ∈ qs, d ≤ n := by
    clear go pos pr safe few
    induction qs with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨n,u⟩ := ih
      refine ⟨n+a,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|t
      · omega
      · have := u d t
        omega
  obtain ⟨n,u⟩ := bound
  obtain ⟨y,k,r⟩ := go n
  exact ⟨y,fun d hd => k d hd (u d hd),r⟩

def copies (b : Nat → Nat) : List Nat → Slots
  | [] => []
  | p::s => ((List.range (b p-1)).map fun i => (p,i)) ++ copies b s

theorem lengthCopies (b : Nat → Nat) (ps : List Nat) : (copies b ps).length = wt ps (fun p => b p-1) := by
  induction ps <;> simp_all [copies,wt]

theorem memCopies {b : Nat → Nat} {x : Slot} {ps : List Nat} : x ∈ copies b ps ↔ x.1 ∈ ps ∧ x.2 < b x.1-1 := by
  rcases x with ⟨p,i⟩
  induction ps with
  | nil => simp [copies]
  | cons a s ih =>
    simp [copies,ih]
    by_cases h : p=a
    · subst a; simp
    · simp [h,Ne.symm h]

theorem ndCopies (b : Nat → Nat) (ps : List Nat) (h : ps.Nodup) : (copies b ps).Nodup := by
  induction ps with
  | nil => simp [copies]
  | cons p s ih =>
    obtain ⟨g,nd⟩ := List.nodup_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨ndMap _ List.nodup_range (by simp),ih nd,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact g (memCopies.mp hy).1

/-- For each nonempty selection of prime powers of an irredundant cover,
the number of moduli meeting the selection exceeds the sum of the digit capacities. -/
theorem incidence (b : Nat → Nat) (a : RS) (mods ps : List Nat) (cv : covers a mods)
    (irr : essential a mods) (nm : mods.Nodup) (np : ps.Nodup) (pos : 0<ps.length)
    (pr : ∀ p ∈ ps, power b p) (active : ∀ p ∈ ps, ∃ m ∈ mods, p ∣ m) :
    wt ps (fun p => b p-1) < (near divides (copies b ps) mods).length := by
  rw [← lengthCopies b]
  have nonempty : 0 < (copies b ps).length := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    have := (pr p hp).1.1
    have g : (p,0) ∈ copies b ps := memCopies.mpr ⟨hp,by dsimp;omega⟩
    apply List.length_pos_iff.mpr
    intro h
    simp [h] at g
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨s,ns,sub,ne,f,edge,full⟩ :=
    partialAssignment divides (copies b ps) mods (ndCopies b ps np) nm nonempty (by
      intro x hx
      obtain ⟨m,hm,d⟩ := active x.1 (memCopies.mp hx).1
      exact ⟨m,hm,decide_eq_true d⟩) few
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ne)
  obtain ⟨m,hm,d⟩ := active u.1 (memCopies.mp (sub hu)).1
  obtain ⟨x,hx⟩ := irr m hm
  let qs := ps.filter (fun p => s.any fun v => decide (v.1=p))
  have mem (p : Nat) : p ∈ qs ↔ ∃ v ∈ s, v.1=p := by
    constructor
    · intro h
      simpa using (List.mem_filter.mp h).2
    · rintro ⟨v,hv,rfl⟩
      exact List.mem_filter.mpr ⟨(memCopies.mp (sub hv)).1, List.any_eq_true.mpr ⟨v,hv,by simp⟩⟩
  let j := apart mods (near divides s mods)
  have safe : ∀ p ∈ qs, ∀ k ∈ j, ¬ p ∣ k := by
    intro p hp k hk div
    obtain ⟨v,hv,rfl⟩ := (mem p).mp hp
    obtain ⟨g,no⟩ := memApart.mp hk
    exact no (memNear.mpr ⟨g,v,hv,decide_eq_true div⟩)
  let one := fun p => s.filter (fun v => decide (v.1=p))
  let ban := fun p => (one p).map (fun v => a (f v)%p)
  have small : ∀ p ∈ qs, (ban p).length < b p := by
    intro p hp
    have pp := (pr p (List.mem_filter.mp hp).1).1.1
    have le : (one p).length ≤ (copies b [p]).length := by
      apply leSize _ _ (ns.sublist List.filter_sublist)
      intro v hv
      obtain ⟨vs,g⟩ := List.mem_filter.mp hv
      exact memCopies.mpr ⟨by simpa using g,(memCopies.mp (sub vs)).2⟩
    simp [lengthCopies,wt] at le
    simp only [ban,List.length_map]
    omega
  obtain ⟨y,avoid,stay⟩ := movePower x j qs b
    (fun p h => pr p (List.mem_filter.mp h).1) safe ban small
  obtain ⟨k,hk,hit⟩ := cv y
  by_cases touched : k ∈ near divides s mods
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (full k touched)
    -- The matched function must choose a divisor of the assigned modulus.
    have div : v.1 ∣ f v := by
      exact of_decide_eq_true (show divides v (f v) = true from edge v hv)
    apply avoid v.1 ((mem _).mpr ⟨v,hv,rfl⟩)
    apply List.mem_map.mpr
    refine ⟨v,List.mem_filter.mpr ⟨hv,by simp⟩,?_⟩
    rw [← Nat.mod_mod_of_dvd (a (f v)) div,←hit,Nat.mod_mod_of_dvd _ div]
  · have kj : k ∈ j := memApart.mpr ⟨hk,touched⟩
    rw [stay k kj] at hit
    have eq := hx k hk hit
    exact touched (eq.symm ▸ (memNear.mpr ⟨hm,u,hu,decide_eq_true d⟩ : m ∈ near divides s mods))

theorem incidenceZ (b : Nat → Nat) (a : Nat → Int) (mods ps : List Nat) (cv : coversZ a mods)
    (irr : irredZ a mods) (nm : mods.Nodup) (np : ps.Nodup) (pos : 0<ps.length)
    (pr : ∀ p ∈ ps, power b p) (active : ∀ p ∈ ps, ∃ m ∈ mods, p ∣ m)
    (positive : ∀ m ∈ mods, 0<m) :
    wt ps (fun p => b p-1) < (near divides (copies b ps) mods).length := by
  apply incidence b _ _ _ (restrictNat a mods cv) _ nm np pos pr active
  intro m hm
  obtain ⟨x,hx⟩ := irr m hm
  obtain ⟨b,hb,h⟩ := shared mods positive
  refine ⟨(x%(b:Int)).toNat,?_⟩
  intro k hk hit
  apply hx k hk
  have kb : (k:Int) ∣ (b:Int) := by
    obtain ⟨t,ht⟩ := h k hk
    exact ⟨(t:Int),by rw [ht];simp⟩
  have pk := positive k hk
  have rem : (a k% (k:Int)).toNat % k = (a k% (k:Int)).toNat := by
    have g := Int.emod_lt_of_pos (a k) (by omega : 0<(k:Int))
    exact Nat.mod_eq_of_lt (by omega)
  rw [rem] at hit
  have eq : ((x%(b:Int)).toNat:Int)%(k:Int) = ((a k%(k:Int)).toNat:Int) :=
    congrArg Int.ofNat hit
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b:Int) ≠ 0)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (k:Int) ≠ 0)),
      Int.emod_emod_of_dvd _ kb] at eq
  exact eq

/-- The same bound using the union of the actual divisibility filters. -/
theorem localBound (b : Nat → Nat) (a : Nat → Int) (mods ps : List Nat) (cv : coversZ a mods)
    (irr : irredZ a mods) (nm : mods.Nodup) (np : ps.Nodup) (pos : 0<ps.length)
    (pr : ∀ p ∈ ps, power b p) (active : ∀ p ∈ ps, ∃ m ∈ mods, p ∣ m)
    (positive : ∀ m ∈ mods, 0<m) :
    1 + wt ps (fun d => b d-1) ≤
      (mods.filter fun m => ps.any (fun d => decide (d ∣ m))).length := by
  rw [Nat.add_comm 1]
  refine Nat.le_trans (incidenceZ b a mods ps cv irr nm np pos pr active positive) ?_
  apply lenSub _ _ (nm.sublist List.filter_sublist)
  intro m hm
  obtain ⟨g,x,hx,e⟩ := memNear.mp hm
  exact List.mem_filter.mpr ⟨g,List.any_eq_true.mpr ⟨x.1,(memCopies.mp hx).1,e⟩⟩

/-- All exponent intervals, with no bound on the exponent. -/
theorem layers (p k n : Nat) (hp : prime p) (hn : 0<n)
    (a : Nat → Int) (mods : List Nat) (cv : coversZ a mods)
    (irr : irredZ a mods) (nm : mods.Nodup) (positive : ∀ m ∈ mods, 0<m)
    (active : ∃ m ∈ mods, p^(k+n) ∣ m) :
    1 + n*(p-1) ≤ (mods.filter fun m => decide (p^(k+1) ∣ m)).length := by
  let ds := (List.range n).map (fun i => p^(k+i+1))
  have distinct : ds.Nodup := by
    apply ndMap _ List.nodup_range
    intro i _ j _ h
    have e : 1<p := hp.1
    have eq : p^(k+i+1)=p^(k+j+1) := h
    rcases Nat.lt_trichotomy i j with g|g|g
    · exact False.elim ((Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right e).mpr
        (show k+i+1<k+j+1 by omega))) eq)
    · exact g
    · exact False.elim ((Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right e).mpr
        (show k+j+1<k+i+1 by omega))) eq.symm)
  have w (t : List Nat) : wt t (fun _ => p-1) = t.length*(p-1) := by
    induction t with
    | nil => simp [wt]
    | cons m tail ih => simp [wt,ih,Nat.succ_mul,Nat.add_comm]
  have z := localBound (fun _ => p) a mods ds cv irr nm distinct (by simpa [ds] using hn)
    (by
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨hp,k+i,rfl⟩)
    (by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      obtain ⟨m,hm,dv⟩ := active
      have := List.mem_range.mp hi
      exact ⟨m,hm,Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) dv⟩) positive
  rw [w,show ds.length=n by simp [ds]] at z
  refine Nat.le_trans z ?_
  apply lenSub _ _ (nm.sublist List.filter_sublist)
  intro m hm
  obtain ⟨g,v⟩ := List.mem_filter.mp hm
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp v
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  exact List.mem_filter.mpr ⟨g,decide_eq_true
    (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (of_decide_eq_true h))⟩

end EP273.Marriage.Digits

import OneExtra
import Ranks
/-! The signed formulation of the one-extra-prime obstruction. -/
namespace EP273.Rotation
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem hasFactor (n : Nat) (gt : 1<n) : ∃ p, prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : prime n
    · exact ⟨n,z,Nat.dvd_refl _⟩
    have d : ∃ m, 1<m ∧ m ∣ n ∧ m≠n := by
      apply Classical.byContradiction
      intro no
      exact z ⟨gt,fun m g h => Classical.byContradiction (fun ne => no ⟨m,g,h,ne⟩)⟩
    obtain ⟨m,high,dv,ne⟩ := d
    have le := Nat.le_of_dvd (by omega : 0<n) dv
    obtain ⟨p,hp,h⟩ := ih m (by omega) high
    exact ⟨p,hp,Nat.dvd_trans h dv⟩

def limited (q m : Nat) := ∀ p, prime p → 7<p → p ∣ m → p=q

theorem extract (q n : Nat) (pos : 0<n) (lim : limited q n) :
    ∃ e s, smooth s ∧ 2*n = q^e*s := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=1
    · subst n
      exact ⟨0,2,⟨0,0,0,0,rfl⟩,by simp⟩
    obtain ⟨p,hp,b,d⟩ := hasFactor n (by omega)
    have h := hp.1
    have pb : 0<b := by
      by_cases w : b=0
      · simp [w] at d;omega
      omega
    have lt : b<n := by
      have y := Nat.mul_le_mul_right b h
      omega
    have dv : b ∣ n := d.symm ▸ Nat.dvd_mul_left b p
    obtain ⟨e,s,sm,eq⟩ := ih b lt pb (fun j jp g t => lim j jp g (Nat.dvd_trans t dv))
    have y : 2*n=p*(q^e*s) := by rw [d,←eq]; ac_rfl
    by_cases rough : 7<p
    · have u := lim p hp rough ⟨b,d⟩
      exact ⟨e+1,s,sm,by rw [y,u,Nat.pow_succ]; ac_rfl⟩
    have o : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      by_cases w : 2 ∣ p
      · exact .inl (hp.2 2 (by decide) w).symm
      omega
    refine ⟨e,p*s,?_,by rw [y]; ac_rfl⟩
    obtain ⟨a,f,c,k,rfl⟩ := sm
    rcases o with rfl|rfl|rfl|rfl
    · exact ⟨a+1,f,c,k,by unfold form; rw [Nat.pow_succ]; ac_rfl⟩
    · exact ⟨a,f+1,c,k,by unfold form; rw [Nat.pow_succ]; ac_rfl⟩
    · exact ⟨a,f,c+1,k,by unfold form; rw [Nat.pow_succ]; ac_rfl⟩
    · exact ⟨a,f,c,k+1,by unfold form; rw [Nat.pow_succ]; ac_rfl⟩

theorem split (q m : Nat) (ok : eligible m) (lim : limited q m) :
    smooth m ∨ layer q m := by
  have lo := ok.1
  have d : 2 ∣ m := by
    by_cases z : 2 ∣ m+1
    · have h := ok.2.2 2 (by decide) z
      omega
    omega
  obtain ⟨n,eq⟩ := d
  obtain ⟨e,s,sm,b⟩ := extract q n (by omega)
    (fun p hp gt dv => lim p hp gt (Nat.dvd_trans dv (by rw [eq];exact Nat.dvd_mul_left _ _)))
  cases e with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at b; exact .inl (by rwa [eq,b])
  | succ i => exact .inr ⟨i,s,sm,by rw [eq,b,Nat.pow_succ]; ac_rfl⟩

def occurs (l : List Nat) (q : Nat) := prime q ∧ 7<q ∧ ∃ m ∈ l, q ∣ m

theorem anotherNat (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : covers a l)
    (q : Nat) (hq : 7<q) (p : prime q) : ∃ r, occurs l r ∧ r≠q := by
  apply Classical.byContradiction
  intro none
  have u (m : Nat) (hm : m ∈ l) : eligible m ∧ (smooth m ∨ layer q m) := by
    refine ⟨ok m hm,split q m (ok m hm) ?_⟩
    intro r pr g dv
    exact Classical.byContradiction fun ne => none ⟨r,⟨pr,g,m,hm,dv⟩,ne⟩
  obtain ⟨L,_,_,h⟩ := uniform a l q hq p nd u
  have miss : 0<missed a l L := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp miss)
  obtain ⟨m,hm,e⟩ := cv x
  exact (of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m hm)) e

theorem twoNat (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : covers a l) :
    ∃ q r, occurs l q ∧ occurs l r ∧ q<r := by
  have p : prime 11 := by
    refine ⟨by decide,?_⟩
    intro m g d
    have le := Nat.le_of_dvd (by decide : 0<11) d
    have h : ∀ k : Fin 12, 1<k.val → k.val ∣ 11 → k.val=11 := by decide
    exact h ⟨m,by omega⟩ g d
  obtain ⟨q,s,_⟩ := anotherNat l a nd ok cv 11 (by decide) p
  obtain ⟨r,t,ne⟩ := anotherNat l a nd ok cv q s.2.1 s.1
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact ⟨r,q,t,s,h⟩
  · exact ⟨q,r,s,t,h⟩

theorem twoPrimes (l : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    ∃ q r, occurs l q ∧ occurs l r ∧ q<r :=
  twoNat l _ nd ok (restrictNat a l cv)

open Marriage Support in
theorem twentyThree (l : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    23 ≤ (l.filter (among (fun q => 7<q))).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨q,r,hq,hr,lt⟩ := twoNat s _ ns (fun m hm => ok m (sub hm)) cs
  have np : [q,r].Nodup := by simp [Nat.ne_of_lt lt]
  have on (p : Nat) (h : p ∈ [q,r]) : activeOn s p ∧ 7<p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨⟨hq.1,hq.2.2⟩,hq.2.1⟩
    · exact ⟨⟨hr.1,hr.2.2⟩,hr.2.1⟩
  have b := countSelected a l s [q,r] (fun p => 7<p) sub ns cs irr np (by simp) on
  have g := costFrom 7 13 [q,r] np (fun p h => ⟨(on p h).1.1,(on p h).2⟩)
  rw [show deficitFrom 7 13 = 2 from by decide +kernel,
    show [q,r].length = 2 from rfl] at g
  omega

end EP273.Rotation

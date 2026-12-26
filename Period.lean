import Core
namespace EP273
set_option maxHeartbeats 2000000
def alive (a : RS) (h : Nat) := (List.range (5040*h)).filter (clear a)
def slice (s : List Nat) (r : Nat) := (s.filter (fun x => flag r x 6)).length

theorem tally (s : List Nat) : six (slice s) = s.length := by
  induction s with
  | nil => simp [six,slice]
  | cons x s ih =>
    have e (r : Nat) : slice (x::s) r = slice s r + 1*bit (flag r x 6) := by
      cases h : flag r x 6 <;> simp [slice,List.filter_cons,h,bit]
    have k := charge x 1
    simp only [six,e,List.length_cons] at *
    omega

theorem per (a : RS) (x z : Nat) (h : clear a x = true) :
    clear a (x+5040*z) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have div : m ∣ 5040 := by
    have v : headMods.all (fun m => decide (m ∣ 5040)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp v m hm)
  have e : (x+5040*z)%m = x%m := by
    obtain ⟨k,hk⟩ := div
    rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  simp only [e]
  exact List.all_eq_true.mp h m hm

theorem periodRow (a : RS) (h r : Nat) (hr : r<6) :
    (cell a r).length * h ≤ slice (alive a h) r := by
  let s := box (cell a r) (List.range h)
  let f := fun p : Nat × Nat => r + 6*p.1 + 5040*p.2
  have nd : s.Nodup := ndBox (List.nodup_range.sublist List.filter_sublist) List.nodup_range
  have inj : ∀ p ∈ s, ∀ q ∈ s, f p = f q → p=q := by
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq e
    simp only [s,cell,inBox,List.mem_filter,List.mem_range] at hp hq
    simp only [f,Prod.mk.injEq] at *
    constructor <;> omega
  have sub : ∀ x ∈ s.map f, x ∈ (alive a h).filter (fun n => flag r n 6) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hx
    simp only [s,cell,inBox,List.mem_filter,List.mem_range] at hij
    simp only [alive,List.mem_filter,List.mem_range,f]
    refine ⟨⟨by omega,per a _ j hij.1.2⟩,?_⟩
    unfold flag
    have e : r+6*i+5040*j = r+6*(i+840*j) := by omega
    simp [e]
  have le := lenSub _ _ (ndMap f nd inj) sub
  simpa only [s,List.length_map,lenBox,List.length_range,slice] using le

theorem periodQuota (a : RS) (h : Nat) : quota a*h ≤ (alive a h).length := by
  apply Nat.le_trans (Nat.mul_le_mul_right h (coreQuota a))
  rw [← tally]
  have h0 := periodRow a h 0 (by decide)
  have h1 := periodRow a h 1 (by decide)
  have h2 := periodRow a h 2 (by decide)
  have h3 := periodRow a h 3 (by decide)
  have h4 := periodRow a h 4 (by decide)
  have h5 := periodRow a h 5 (by decide)
  simp only [six,Nat.add_mul]
  omega

theorem periodLower (a : RS) (h : Nat) : 1510*h ≤ (alive a h).length := by
  refine Nat.le_trans (Nat.mul_le_mul_right h ?_) (periodQuota a h)
  unfold quota target
  split <;> first | decide | split <;> decide

def covers (a : RS) (mods : List Nat) : Prop :=
  ∀ x : Nat, ∃ m ∈ mods, x % m = a m % m
def fee (n m : Nat) := n/m

theorem unionFee (a : RS) (l s : List Nat) (n : Nat) (nd : s.Nodup)
    (lt : ∀ x ∈ s, x<n) (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ n)
    (cv : ∀ x ∈ s, ∃ m ∈ l, x%m = a m%m) :
    s.length ≤ wt l (fee n) := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons x s => simpa using cv x (by simp)
  | cons m l ih =>
    have hm := pos m (by simp)
    have dv := div m (by simp)
    let p := fun x => decide (x%m=a m%m)
    have aux : (s.filter p).length ≤ n/m := by
      have inj : ∀ x ∈ s.filter p, ∀ y ∈ s.filter p, x/m=y/m → x=y := by
        intro x hx y hy e
        have h1 := Nat.mod_add_div x m
        have h2 := Nat.mod_add_div y m
        rw [e] at h1
        simp [p] at hx hy
        omega
      have sub : ∀ z ∈ (s.filter p).map (fun x => x/m), z ∈ List.range (n/m) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        apply List.mem_range.mpr
        exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.div_mul_cancel dv]; exact lt x (List.mem_filter.mp hx).1)
      simpa using lenSub _ _ (ndMap _ (nd.sublist List.filter_sublist) inj) sub
    have aux' : (free s p).length ≤ wt l (fee n) := by
      apply ih _ (nd.sublist List.filter_sublist)
        (fun x h => lt x (List.mem_filter.mp h).1)
        (fun k h => pos k (by simp [h])) (fun k h => div k (by simp [h]))
      intro x hx
      simp [free,p] at hx
      obtain ⟨d,hd,e⟩ := cv x hx.1
      rcases List.mem_cons.mp hd with h|h
      · subst d; exact (hx.2 e).elim
      · exact ⟨d,h,e⟩
    have := del s p
    rw [wt,fee]
    omega
end EP273

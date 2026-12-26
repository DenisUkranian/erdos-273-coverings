import Basics
namespace EP273
set_option maxHeartbeats 4000000
abbrev RS := Nat → Nat
def headMods := [4,6,10,12,16,18,30,42]
def flag (u v d : Nat) := decide (u % d = v % d)
def bit (b : Bool) : Nat := if b then 1 else 0
def hit (m r v i : Nat) := decide ((r + 6*i) % m = v)
def forbid (a : RS) (r m : Nat) := hit m r (a m % m)
def clear (a : RS) (x : Nat) := headMods.all fun m => decide (x % m ≠ a m % m)
def cell (a : RS) (r : Nat) :=
  (List.range 840).filter (fun t => clear a (r + 6*t))

def check (m n d w : Nat) : Bool := (List.range 6).all fun r =>
  (List.range m).all fun v =>
    decide (((List.range n).filter (hit m r v)).length ≤ w * bit (flag r v d))

theorem cap (a : RS) {r m n d w : Nat} (hr : r < 6)
    (hm : 0 < m) (hd : d ∣ m) (h : check m n d w = true)
    (s : List Nat) (hs : s.Nodup) (hi : ∀ x ∈ s, x < n) :
    s.length ≤ (free s (forbid a r m)).length + w * bit (flag r (a m) d) := by
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 (a m % m) (List.mem_range.mpr (Nat.mod_lt _ hm)))
  simp only [flag,Nat.mod_mod_of_dvd (a m) hd] at h2
  exact Nat.le_trans (del' n s (forbid a r m) hs hi) (Nat.add_le_add_left h2 _)

def X (a : RS) (r : Nat) :=
  free (free (free (List.range 8) (forbid a r 4)) (forbid a r 16)) (forbid a r 12)
def Y (a : RS) (r : Nat) := free (List.range 3) (forbid a r 18)
def Z (a : RS) (r : Nat) := free (free (List.range 5) (forbid a r 10)) (forbid a r 30)
def W (a : RS) (r : Nat) := free (List.range 7) (forbid a r 42)

def rect (u v w i j k l : Bool) : Nat :=
  (8-4*bit u-bit w-4*bit i) * ((3-bit j)*((5-bit v-bit k)*(7-bit l)))

theorem gridBound (a : RS) {r : Nat} (hr : r < 6) :
    rect (flag r (a 4) 2) (flag r (a 10) 2) (flag r (a 16) 2)
      (flag r (a 12) 6) (flag r (a 18) 6) (flag r (a 30) 6) (flag r (a 42) 6) ≤
    (X a r).length * ((Y a r).length * ((Z a r).length * (W a r).length)) := by
  have hx := @cap a r 4 8 2 4 hr (by decide) (by decide) (by decide +kernel)
    (List.range 8) List.nodup_range (fun _ h => List.mem_range.mp h)
  have hx' := @cap a r 16 8 2 1 hr (by decide) (by decide) (by decide +kernel)
    (free (List.range 8) (forbid a r 4)) (List.nodup_range.sublist List.filter_sublist)
    (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
  have hx'' := @cap a r 12 8 6 4 hr (by decide) (by decide) (by decide +kernel)
    (free (free (List.range 8) (forbid a r 4)) (forbid a r 16))
    ((List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist)
    (fun _ h => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1)
  have hy := @cap a r 18 3 6 1 hr (by decide) (by decide) (by decide +kernel)
    (List.range 3) List.nodup_range (fun _ h => List.mem_range.mp h)
  have hz := @cap a r 10 5 2 1 hr (by decide) (by decide) (by decide +kernel)
    (List.range 5) List.nodup_range (fun _ h => List.mem_range.mp h)
  have hz' := @cap a r 30 5 6 1 hr (by decide) (by decide) (by decide +kernel)
    (free (List.range 5) (forbid a r 10)) (List.nodup_range.sublist List.filter_sublist)
    (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
  have hw := @cap a r 42 7 6 1 hr (by decide) (by decide) (by decide +kernel)
    (List.range 7) List.nodup_range (fun _ h => List.mem_range.mp h)
  simp only [List.length_range, Nat.one_mul] at *
  unfold X Y Z W rect
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))

abbrev Point := Nat × Nat × Nat × Nat
def crt : Point → Nat
  | (i,j,k,l) => (105*i+280*j+336*k+120*l)%840
def coords (t : Nat) : Point := (t%8,t%3,t%5,t%7)
def cells (a : RS) (r : Nat) := box (X a r) (box (Y a r) (box (Z a r) (W a r)))

theorem invCRT (a : RS) (r : Nat) (p : Point) (hp : p ∈ cells a r) :
    coords (crt p) = p := by
  rcases p with ⟨i,j,k,l⟩
  simp only [cells,inBox,X,Y,Z,W,free,List.mem_filter,List.mem_range] at hp
  unfold coords crt
  simp only [Prod.mk.injEq]
  rw [Nat.mod_mod_of_dvd _ (show 8 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 3 ∣ 840 by decide),
      Nat.mod_mod_of_dvd _ (show 5 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 7 ∣ 840 by decide)]
  let v := 105*i+280*j+336*k+120*l
  have i8 : v = i+8*(13*i+35*j+42*k+15*l) := by unfold v; omega
  have j3 : v = j+3*(35*i+93*j+112*k+40*l) := by unfold v; omega
  have k5 : v = k+5*(21*i+56*j+67*k+24*l) := by unfold v; omega
  have l7 : v = l+7*(15*i+40*j+48*k+17*l) := by unfold v; omega
  change v % 8=i ∧ v % 3=j ∧ v % 5=k ∧ v % 7=l
  refine ⟨?_,?_,?_,?_⟩
  · rw [i8,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.1.1.1.1]
  · rw [j3,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.2.1.1]
  · rw [k5,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.2.2.1.1.1]
  · rw [l7,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.2.2.2.1]

theorem project (r t m n : Nat) (h : m ∣ 6*n) :
    (r + 6*(t%n))%m = (r + 6*t)%m := by
  obtain ⟨k,hk⟩ := h
  conv => rhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div t n]
  rw [Nat.mul_add,← Nat.mul_assoc 6 n,hk,Nat.mul_assoc,← Nat.add_assoc,
      Nat.add_mul_mod_self_left]

theorem placed (a : RS) {r : Nat} (hn : flag r (a 6) 6 = false) (p : Point)
    (hp : p ∈ cells a r) : crt p ∈ cell a r := by
  have hinv := invCRT a r p hp
  generalize et : crt p = t at hinv ⊢
  have ht : t < 840 := by
    rw [← et]
    unfold crt
    exact Nat.mod_lt _ (by decide)
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ht, ?_⟩
  rw [← hinv] at hp
  simp [cells,coords,X,Y,Z,W,free,forbid,hit] at hp
  simp [flag] at hn
  simp [clear,headMods]
  rw [project r t 4 8 (by decide), project r t 16 8 (by decide), project r t 12 8 (by decide),
      project r t 18 3 (by decide), project r t 10 5 (by decide), project r t 30 5 (by decide),
      project r t 42 7 (by decide)] at hp
  exact ⟨hp.1.2.2.2, hn, hp.2.2.1.2.2, hp.1.2.1, hp.1.2.2.1, hp.2.1.2, hp.2.2.1.2.1, hp.2.2.2.2⟩

theorem region (a : RS) {r : Nat} (hr : r < 6) (hn : flag r (a 6) 6 = false) :
    rect (flag r (a 4) 2) (flag r (a 10) 2) (flag r (a 16) 2)
      (flag r (a 12) 6) (flag r (a 18) 6) (flag r (a 30) 6) (flag r (a 42) 6) ≤
    (cell a r).length := by
  have hd : (cells a r).Nodup := by
    unfold cells X Y Z W free
    repeat' first | apply ndBox | apply List.Nodup.sublist List.filter_sublist | exact List.nodup_range
  have inj : ∀ p ∈ cells a r, ∀ q ∈ cells a r, crt p = crt q → p=q := by
    intro p hp q hq eq
    exact (invCRT a r p hp).symm.trans ((congrArg coords eq).trans (invCRT a r q hq))
  have h := lenSub _ (cell a r) (ndMap crt hd inj) (by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact placed a hn p hp)
  simp only [cells,List.length_map,lenBox] at h
  exact Nat.le_trans (gridBound a hr) h
end EP273

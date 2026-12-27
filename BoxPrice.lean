import Rectangle
/-! A counting inequality on any rectangle of residue classes. -/
namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 4000000

def cost (ts : List Rule) (D m : Nat) := (D*factors ts m + (m-1))/m

theorem rate (ts : List Rule) (D L m : Nat) (mp : 0<m) (d : m ∣ L) :
    factors ts m * fee L m * D ≤ cost ts D m * L := by
  have e := Nat.mod_add_div (D*factors ts m+(m-1)) m
  have g := Nat.mod_lt (D*factors ts m+(m-1)) mp
  have h : D*factors ts m ≤ m * cost ts D m := by unfold cost; omega
  have u := Nat.mul_le_mul_right (fee L m) h
  rw [Nat.mul_comm m,Nat.mul_assoc (cost ts D m),show m * fee L m=L from
    Nat.mul_div_cancel' d] at u
  rw [Nat.mul_comm _ D,←Nat.mul_assoc]
  exact u

theorem boxPrice (a : RS) (s l : List Nat) (ts : List Rule) (D L : Nat) (lp : 0<L)
    (div : ∀ m ∈ s, m ∣ L) (ok : sound L ts) (av : ∀ t ∈ ts, ∀ m ∈ s, ¬t.q ∣ m)
    (dv : ∀ m ∈ l, m ∣ L)
    (cv : ∀ x ∈ (roots a s L).filter (test ts), ∃ m ∈ l, x%m=a m%m) :
    widthAll ts * missed a s L * D ≤ wt l (cost ts D) * L := by
  let A := (roots a s L).filter (test ts)
  have sub : A.Sublist (List.range L) := List.filter_sublist.trans List.filter_sublist
  have low : A.length ≤ wt l (hitFee a A) := by
    rw [←hitTotal,←Nat.mul_one A.length,
      ←sumConstant (s:=A) (fun _ => 1) 1 (fun _ _ => rfl)]
    apply wtMono
    intro x hx
    obtain ⟨m,hm,hit⟩ := cv x hx
    have h := wtSingle l (fun m => if x%m=a m%m then 1 else 0) m hm
    simp only [if_pos hit] at h
    exact h
  rw [←onSmooth a s L ts lp div ok av]
  refine Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (volume ts) low)) ?_
  rw [wtTimes,wtTimes,wtTimes]
  apply wtMono
  intro m hm
  have e : hitFee a A m ≤ ((block m (a m%m) L).filter (test ts)).length := by
    apply lenSub _ _ ((List.nodup_range.sublist sub).sublist List.filter_sublist)
    intro x hx
    obtain ⟨ma,h⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨sub.subset ma,h⟩,(List.mem_filter.mp ma).2⟩
  have k := Nat.le_trans (Nat.mul_le_mul_right (volume ts) e)
      (onBlock m (a m%m) L ts lp (dv m hm) ok)
  exact Nat.le_trans (Nat.mul_le_mul_right D k)
    (rate ts D L m (Nat.pos_of_dvd_of_pos (dv m hm) lp) (dv m hm))

theorem pay (l pool : List Nat) (f : Nat → Nat) (k : Nat) (nd : l.Nodup)
    (small : ∀ m ∈ l, k < f m → m ∈ pool) :
    wt l f ≤ l.length * k + wt pool (fun m => f m - k) := by
  let v := fun m => decide (k < f m)
  have h : wt l f ≤ wt l (fun m => k+(if v m then f m - k else 0)) := by
    apply wtMono
    intro m _
    simp only [v,decide_eq_true_eq]
    split <;> omega
  rw [wtPlus,sumConstant _ k (fun _ _ => rfl),wtIndicator l v (fun m => f m-k)] at h
  apply Nat.le_trans h
  exact Nat.add_le_add_left (wtSub _ _ _ (nd.sublist List.filter_sublist)
    fun m hm => small m (List.mem_filter.mp hm).1
      (of_decide_eq_true (List.mem_filter.mp hm).2)) _

end EP273.Rotation

import OneWheel
import Seven
/-! A lower bound on the exclusive density of a single smooth
class implies an explicit upper bound on its modulus. -/
namespace EP273.Rotation
set_option autoImplicit false
set_option maxHeartbeats 3000000

def exclusive (a : RS) (m : Nat) (other : List Nat) (L : Nat) :=
  (List.range L).filter fun x => decide (x%m=a m%m) && away a other x

theorem oneClass (a : RS) (m : Nat) (other : List Nat) (L h : Nat)
    (ok : eligible m) (dv : m ∣ L)
    (privateBound : h*L < 10^12*(exclusive a m other L).length) :
    h*m < 10^12 := by
  let A := exclusive a m other L
  have sub : A.Sublist (List.range L) := List.filter_sublist
  have b := unionFee a [m] A L (List.nodup_range.sublist sub)
    (fun _ hx => List.mem_range.mp (sub.subset hx))
    (by simp;have := ok.1;omega) (by simpa) (fun x hx =>
      ⟨m,by simp,by have z := (List.mem_filter.mp hx).2; simp only [Bool.and_eq_true,decide_eq_true_eq] at z; exact z.1⟩)
  simp only [wt,fee,Nat.add_zero] at b
  have g : h*L < 10^12*(L/m) := Nat.lt_of_lt_of_le privateBound (Nat.mul_le_mul_left _ b)
  have y := Nat.mul_lt_mul_of_pos_right g (show 0<m by have := ok.1;omega)
  rw [Nat.mul_assoc (10^12),Nat.div_mul_cancel dv,Nat.mul_right_comm h L] at y
  apply Nat.lt_of_not_ge
  exact fun no => Nat.not_le_of_lt y (Nat.mul_le_mul_right L no)

theorem lastGap (m : Nat) (ok : eligible m) (sm : smooth m)
    (cap : m ≤ 4632) : m ≤ 4480 := by
  apply Nat.le_of_not_gt
  intro big
  have e (p k j : Nat) (pos : 0<p) (d : p^k ∣ m) (lim : 4632<p^(j+1)) : k≤j := by
    apply Nat.le_of_not_gt
    intro z
    have u := Nat.le_of_dvd (by omega : 0<m) d
    have v : p^(j+1) ≤ p^k := Nat.pow_le_pow_right pos z
    omega
  have d : m ∣ form 12 7 5 4 := by
    obtain ⟨a,b,c,f,eq⟩ := sm
    have h : form a b c f ∣ m := by rw [eq];exact Nat.dvd_refl _
    have d2 := Nat.dvd_trans (Nat.dvd_mul_right (2^a) _) h
    have d3 := Nat.dvd_trans (Nat.dvd_mul_left _ (2^a)) h
    have d5 := Nat.dvd_trans (Nat.dvd_mul_left _ (3^b)) d3
    have d7 := Nat.dvd_trans (Nat.dvd_mul_left _ (5^c)) d5
    have a2 := e 2 a 12 (by decide) d2 (by decide)
    have a3 := e 3 b 7 (by decide) (Nat.dvd_trans (Nat.dvd_mul_right _ _) d3) (by decide)
    have a5 := e 5 c 5 (by decide) (Nat.dvd_trans (Nat.dvd_mul_right _ _) d5) (by decide)
    have a7 := e 7 f 4 (by decide) (Nat.dvd_trans (Nat.dvd_mul_right _ _) d7) (by decide)
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a2) (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a3)
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a5) (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a7) (Nat.dvd_refl _))))
  have test : ∀ i : Fin 152, let n := 4481+i.val
    n ∣ form 12 7 5 4 → n=4500 ∨ n=4536 ∨ n=4608 := by decide +kernel
  have z := test ⟨m-4481,by omega⟩
  dsimp only at z
  rw [show 4481+(m-4481)=m from by omega] at z
  have p := ok.2.2
  rcases z d with rfl|rfl|rfl
  · have := p 7 (by decide) (by decide);omega
  · have := p 13 (by decide) (by decide);omega
  · have := p 11 (by decide) (by decide);omega

theorem singletonLimit (a : RS) (m : Nat) (other : List Nat) (L : Nat)
    (ok : eligible m) (sm : smooth m) (dv : m ∣ L)
    (transfer : (202486056+13387544)*L < 10^12*(exclusive a m other L).length) :
    m ≤ 4480 := by
  have := oneClass a m other L (202486056+13387544) ok dv transfer
  exact lastGap m ok sm (by omega)

end EP273.Rotation

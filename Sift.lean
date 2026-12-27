import Ten
/-! A residue sieve for an unspecified multiplier and an exact deduction
from a positive part. All masses and charges may be scaled integers. -/
namespace EP273.Sift
open Marriage Distortion
set_option autoImplicit false

theorem unit105 (n : Nat) (big : 7 < n) (pr : prime n) : Nat.gcd 105 n = 1 := by
  have pos := Nat.gcd_pos_of_pos_left n (m := 105) (by decide)
  by_cases h : 1 < Nat.gcd 105 n
  · have eq := pr.2 _ h (Nat.gcd_dvd_right _ _)
    have d := Nat.gcd_dvd_left 105 n
    rw [eq] at d
    have z : n ∣ 5*7 := cancelPrime (b := 3) pr
      (fun k => by have := Nat.le_of_dvd (by decide : 0<3) k; omega) d
    have v : n ∣ 7 := cancelPrime (b := 5) pr
      (fun k => by have := Nat.le_of_dvd (by decide : 0<5) k; omega) z
    have := Nat.le_of_dvd (by decide : 0<7) v
    omega
  · omega

def removed (t f : Nat) : Nat :=
  if Nat.gcd 105 (2*f*t+1) = 1 then 0 else 1

theorem periodic (t f : Nat) : removed (t%105) f = removed t f := by
  have h : (2*f*(t%105)+1)%105 = (2*f*t+1)%105 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.add_mod (2*f*t),Nat.mul_mod (2*f) t]
  unfold removed
  rw [Nat.gcd_rec 105 (2*f*(t%105)+1),Nat.gcd_rec 105 (2*f*t+1),h]

/-- Given a lower bound on the number removed for every unit residue,
at most the remaining number of divisors can give prime successors. -/
theorem wheel (ds : List Nat) (t h : Nat) (large : 7<t) (unit : Nat.gcd 105 t = 1)
    (pos : ∀ f ∈ ds, 0<f)
    (test : ∀ r, r<105 → Nat.gcd r 105 = 1 → h ≤ wt ds (removed r))
    (accept : Nat → Bool)
    (sound : ∀ f ∈ ds, accept f = true → prime (2*f*t+1)) :
    (ds.filter accept).length + h ≤ ds.length := by
  have z := test (t%105) (Nat.mod_lt _ (by decide)) (by rwa [Nat.gcd_rec] at unit)
  apply Nat.le_trans (Nat.add_le_add_left z _)
  clear test z
  induction ds with
  | nil => simp [wt]
  | cons f ds ih =>
    have k := ih (fun i hi => pos i (by simp [hi])) (fun i hi => sound i (by simp [hi]))
    have g := pos f (by simp)
    have ge : t ≤ 2*f*t := Nat.le_mul_of_pos_left t (by omega)
    rw [wt,periodic,List.filter_cons,List.length_cons]
    by_cases b : accept f = true
    · have u := unit105 (2*f*t+1) (by omega) (sound f (by simp) b)
      simp only [b,ite_true,List.length_cons,removed,u]
      omega
    · simp [b]
      have hb : removed t f ≤ 1 := by unfold removed; split <;> decide
      omega

/-- The exact composite deduction and the wheel deduction are disjoint.
The second may be restricted to a finite set of atoms. -/
theorem clipped (s : List Nat) (w base exact wheelSave loss : Nat → Nat) (threshold : Nat)
    (raw : ∀ i ∈ s, exact i ≤ base i)
    (upper : ∀ i ∈ s, loss i ≤ base i - exact i - wheelSave i - threshold) :
    wt s (fun i => w i * loss i) + wt s (fun i => w i * exact i) +
      wt s (fun i => w i * min (base i - exact i) (threshold + wheelSave i))
      ≤ wt s (fun i => w i * base i) := by
  rw [← wtPlus,← wtPlus]
  apply wtMono
  intro i hi
  rw [← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have := raw i hi
  have := upper i hi
  omega

end EP273.Sift

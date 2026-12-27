import Weighted
import Alignment
import Cylinder
/-! Remove labels supported on one coordinate before charging the other
labels. The allowed sets may depend on a common prefix. -/
namespace EP273.Independent
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Axis where
  unit : Nat
  cap : Nat
  live : List Nat
  hit : Nat → Nat → Bool

def kept (u : Axis) := min u.unit (u.cap * u.live.length)
def count (u : Axis) (m : Nat) := (u.live.filter fun i => u.hit i m).length
def localPrice (u : Axis) (m : Nat) := min u.unit (u.cap * count u m)

theorem single (u : Axis) (m : Nat) :
    kept u * count u m ≤ u.live.length * localPrice u m := by
  have small : count u m ≤ u.live.length := List.Sublist.length_le List.filter_sublist
  unfold localPrice kept
  rcases Nat.le_total u.unit (u.cap * count u m) with h | h
  · rw [Nat.min_eq_left h, Nat.mul_comm u.live.length]
    exact Nat.mul_le_mul (Nat.min_le_left _ _) small
  · rw [Nat.min_eq_right h, Nat.mul_left_comm]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

def full : List Axis → Nat
  | [] => 1
  | a::t => a.unit * full t

def mass : List Axis → Nat
  | [] => 1
  | a::t => kept a * mass t

def loss : List Axis → Nat
  | [] => 0
  | a::t => (a.unit - a.cap * a.live.length) * full t + a.unit * loss t

def price : List Axis → Nat → Nat
  | [], _ => 1
  | a::t, m => localPrice a m * price t m

def covered : List Axis → List Nat → Prop
  | [], ms => ms ≠ []
  | a::t, ms => ∀ i ∈ a.live, covered t (ms.filter (a.hit i))

theorem account (t : List Axis) : full t ≤ loss t + mass t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    have h : a.unit = (a.unit - a.cap * a.live.length) + kept a := by unfold kept; omega
    have z := Nat.mul_le_mul_left (kept a) ih
    rw [Nat.mul_add] at z
    have v := Nat.mul_le_mul_right (loss t) (show kept a ≤ a.unit from Nat.min_le_left _ _)
    rw [full,loss,mass]
    conv => lhs; rw [h,Nat.add_mul]
    omega

theorem budget (t : List Axis) (ms : List Nat) (cv : covered t ms) :
    mass t ≤ wt ms (price t) := by
  induction t generalizing ms with
  | nil =>
    cases ms with
    | nil => exact (cv (by rfl)).elim
    | cons m ms => simp [mass,wt,price]
  | cons a t ih =>
    by_cases h : 0<a.live.length
    · have z : a.live.length * mass t ≤ wt ms (fun m => count a m * price t m) := by
        rw [←sumConstant (s:=a.live) (fun _ => mass t) (mass t) (by simp)]
        let f := fun i m => if a.hit i m then price t m else 0
        refine Nat.le_trans (show _ ≤ wt a.live (fun i => wt ms (f i)) from ?_) ?_
        · apply wtMono
          intro i hi
          unfold f
          rw [wtIndicator]
          exact ih _ (cv i hi)
        rw [wtSwap a.live ms f]
        apply wtMono
        intro m _
        dsimp [f]
        rw [wtIndicator,sumConstant _ (price t m) (by simp)]
        exact Nat.le_refl _
      apply Nat.le_of_mul_le_mul_left _ h
      rw [mass,Nat.mul_left_comm a.live.length]
      refine Nat.le_trans (Nat.mul_le_mul_left _ z) ?_
      rw [Alignment.linear, Alignment.linear]
      apply wtMono
      intro m _
      rw [price,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (single a m)
    · have e : a.live.length=0 := by omega
      simp [mass,kept,e]

theorem bound (t : List Axis) (ms : List Nat) (cv : covered t ms) :
    full t ≤ loss t + wt ms (price t) :=
  Nat.le_trans (account t) (Nat.add_le_add_left (budget t ms cv) _)

/-- Choose a different live rectangle at each root. -/
theorem rootsBound (xs ms : List Nat) (t : Nat → List Axis)
    (cv : ∀ x ∈ xs, covered (t x) ms) :
    wt xs (fun x => full (t x)) ≤ wt xs (fun x => loss (t x)) +
      wt ms (fun m => wt xs (fun x => price (t x) m)) := by
  rw [←wtSwap xs ms (fun x => price (t x)),←wtPlus]
  exact wtMono _ _ _ (fun x hx => bound _ _ (cv x hx))

end EP273.Independent

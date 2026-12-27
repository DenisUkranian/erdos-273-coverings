import Independent
import Cover20
/-! A quantitative version with a charge for the surviving points.
All scales and all sums are integers. -/
namespace EP273.Independent
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 5000000

def remaining : List Axis → List Nat → Nat
  | [], ms => if ms = [] then 1 else 0
  | a::t, ms => wt a.live (fun i => remaining t (ms.filter (a.hit i)))

def multiplier : List Axis → Nat
  | [] => 1
  | a::t => a.cap * multiplier t

theorem quantitative (t : List Axis) (ms : List Nat) :
    mass t ≤ wt ms (price t) + multiplier t * remaining t ms := by
  induction t generalizing ms with
  | nil => cases ms <;> simp [mass, price, remaining, multiplier, wt]
  | cons a t ih =>
    by_cases h : 0<a.live.length
    · let f := fun i m => if a.hit i m then price t m else 0
      let holes := fun i => remaining t (ms.filter (a.hit i))
      have z : a.live.length * mass t ≤ wt ms (fun m => count a m * price t m) +
          multiplier t * wt a.live holes := by
        rw [←sumConstant (s:=a.live) (fun _ => mass t) (mass t) (by simp)]
        have e : wt ms (fun m => count a m * price t m) =
            wt a.live (fun i => wt ms (f i)) := by
          rw [wtSwap a.live ms f]
          congr 1
          funext m
          dsimp [f]
          rw [wtIndicator,sumConstant _ (price t m) (by simp)]
          rfl
        rw [e, Alignment.linear, ←wtPlus]
        apply wtMono
        intro i hi
        unfold f
        rw [wtIndicator]
        exact ih _
      apply Nat.le_of_mul_le_mul_left _ h
      rw [mass,Nat.mul_left_comm a.live.length]
      refine Nat.le_trans (Nat.mul_le_mul_left _ z) ?_
      rw [Nat.mul_add, Nat.mul_add a.live.length]
      apply Nat.add_le_add
      · rw [Alignment.linear, Alignment.linear]
        apply wtMono
        intro m _
        rw [price,←Nat.mul_assoc,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (single a m)
      · change kept a * (multiplier t * wt a.live holes) ≤
          a.live.length * (a.cap * multiplier t * wt a.live holes)
        rw [Nat.mul_assoc a.cap, ←Nat.mul_assoc a.live.length, Nat.mul_comm a.live.length]
        exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    · have e : a.live.length=0 := by omega
      simp [mass,kept,e]

theorem integrate (xs ms : List Nat) (t : Nat → List Axis) :
    wt xs (fun x => full (t x)) ≤
      (wt xs (fun x => loss (t x)) + wt ms (fun m => wt xs (fun x => price (t x) m))) +
      wt xs (fun x => multiplier (t x) * remaining (t x) ms) := by
  rw [←wtSwap xs ms (fun x => price (t x)),←wtPlus,←wtPlus]
  apply wtMono
  intro x _
  rw [Nat.add_assoc]
  exact Nat.le_trans (account _) (Nat.add_le_add_left (quantitative _ _) _)

/-- A termwise upper bound and the smooth theorem give a quantitative
obstruction. The comparison with the cylinder sums is an input. -/
theorem gap (s ms : List Nat) (a : RS) (nd : s.Nodup)
    (ok : ∀ m ∈ s, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ s, m ∣ size (945*b))
    (L : Nat) (eqL : L = size (945*b)) (pos : 0<L)
    (t : Nat → List Axis) (D : Nat) (pd : 0<D)
    (same : ∀ x ∈ roots a s L, full (t x) = D)
    (fee : Nat)
    (charge : 10^12*(wt (roots a s L) (fun x => loss (t x)) +
      wt ms (fun m => wt (roots a s L) (fun x => price (t x) m))) ≤ fee*(L*D))
    (c : Nat)
    (room : 1764000000*(8000*fee + c*10^8) < 88506643*10^12*8000)
    (y : Nat)
    (rem : 10000 * wt (roots a s L) (fun x => multiplier (t x) * remaining (t x) ms) ≤ c*y) :
    L*D < 8000*y := by
  have l := RowProof.density20 s a nd ok b div
  rw [←eqL] at l
  have v := Nat.mul_le_mul_right D l
  rw [Nat.mul_assoc,Nat.mul_assoc 1764000000] at v
  have z := integrate (roots a s L) ms t
  rw [sumConstant _ D same] at z
  change missed a s L * D ≤ _ at z
  have pv := Nat.mul_pos pos pd
  apply Nat.lt_of_not_ge
  intro bad
  have upper := Nat.mul_le_mul_left c bad
  have strict := Nat.mul_lt_mul_of_pos_right room pv
  rw [Nat.mul_left_comm c 8000] at upper
  rw [Nat.mul_assoc 1764000000,Nat.add_mul,Nat.mul_assoc 8000,Nat.mul_right_comm c] at strict
  omega

theorem rooms :
    1764000000*(8000*(20535673997+14198109172+15017877754) + 33516*10^8)
      < 88506643*10^12*8000 ∧
    1764000000*(8000*49000000000 + 35280*10^8) < 88506643*10^12*8000 :=
  by decide +kernel

end EP273.Independent

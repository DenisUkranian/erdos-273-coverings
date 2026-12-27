import Packing
/-! Apply the packing inequality before computing the target explicitly.
The tail charge for a root covered by an omitted modulus is paid only once. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem wtIndicator (s : List Nat) (p : Nat → Bool) (w : Nat → Nat) :
    wt s (fun x => if p x then w x else 0) = wt (s.filter p) w := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases h : p x <;> simp [wt,List.filter_cons,h,ih]

theorem smallCapacity (a : RS) (A : List Nat) (before : Nat → List Nat)
    (w : Nat → Nat) (L W m : Nat) (pos : 0<m) (div : m ∣ L)
    (sub : A.Sublist (List.range L)) (bound : ∀ x ∈ A, w x ≤ W) :
    capAt a A before w m * m ≤ W * L := by
  let p := fun x => decide (x%m=a m%m)
  let B := A.filter p
  have cap : capAt a A before w m ≤ wt A (fun x => if p x then W else 0) := by
    apply wtMono
    intro x hx
    by_cases z : x%m=a m%m
    · simpa [p,chargeAt,z] using
        (show (if away a (before m) x then w x else 0) ≤ W from by
          split
          · exact bound x hx
          · exact Nat.zero_le _)
    · simp [p,z,chargeAt]
  rw [wtIndicator,sumConstant _ W (fun _ _ => rfl)] at cap
  have size : B.length ≤ fee L m := by
    have s : B.Sublist (List.range L) := List.filter_sublist.trans sub
    have z := unionFee a [m] B L (List.nodup_range.sublist s)
      (fun x hx => List.mem_range.mp (s.subset hx)) (by simpa)
      (by simpa) (fun x hx => ⟨m,by simp,of_decide_eq_true (List.mem_filter.mp hx).2⟩)
    simpa [wt] using z
  apply Nat.le_trans (Nat.mul_le_mul_right m (Nat.le_trans cap (Nat.mul_le_mul_right W size)))
  rw [Nat.mul_comm _ W,Nat.mul_assoc,fee,Nat.div_mul_cancel div]
  exact Nat.le_refl _

def net (a : RS) (L : Nat) (t : List Step) (w : Nat → Nat) (x : Nat) :=
  w x * liveMass a x L t

theorem netIdentity (a : RS) (head : List Nat) (L : Nat) (t : List Step) (w : Nat → Nat) :
    wt (roots a head L) w * scale t =
      wt (roots a head L) (fun x => w x * loss a x L t) +
      wt (target a head L t) (net a L t w) := by
  rw [target,←wtIndicator,←wtPlus,wtTimes]
  apply congrArg (wt (roots a head L))
  funext x
  rw [←balanceAt a x L t,Nat.mul_add]
  by_cases h : 0<liveMass a x L t
  · simp [h,net]
  · simp [Nat.eq_zero_of_not_pos h,net]

/-- Only moduli at most W * scale(t) * L / (r+1) require a capacity estimate.
The result applies to signed integer covers. -/
theorem weightedZ (z : Nat → Int) (head s pool : List Nat) (L : Nat) (t : List Step)
    (before : Nat → List Nat) (w c : Nat → Nat) (r W : Nat)
    (lp : 0<L) (dv : ∀ m ∈ head ++ s, m ∣ L) (ok : legal L t)
    (nd : s.Nodup) (cv : coversZ z ((head ++ s) ++ labels t))
    (order : ∀ m ∈ s, ∀ n ∈ before m, n ∈ s ∧ n<m)
    (bound : ∀ x < L, w x ≤ W)
    (small : let a := fun m => (z m % (m : Int)).toNat
             ∀ m ∈ s, m ≤ W * scale t * L / (r+1) →
               m ∈ pool ∧ capAt a (target a head L t) before (net a L t w) m ≤ c m) :
    let a := fun m => (z m % (m : Int)).toNat
    wt (roots a head L) w * scale t ≤
      wt (roots a head L) (fun x => w x * loss a x L t) +
      (s.length*r + wt pool (fun m => c m-r)) := by
  let a := fun m => (z m % (m : Int)).toNat
  have sub : (target a head L t).Sublist (List.range L) :=
    List.filter_sublist.trans List.filter_sublist
  have lim (x : Nat) (hx : x ∈ target a head L t) : net a L t w x ≤ W * scale t := by
    exact Nat.mul_le_mul (bound x (List.mem_range.mp (sub.subset hx))) (by
      have := balanceAt a x L t
      omega)
  dsimp only
  rw [netIdentity]
  apply Nat.add_le_add_left
  apply packing _ _ _ _ _ _ _ _ _ _ lp dv ok nd (restrictNat z _ cv) order
  intro f m hm high
  have d := dv m (List.mem_append.mpr (.inr hm))
  have h := smallCapacity a _ before _ _ _ m (Nat.pos_of_dvd_of_pos d lp) d sub lim
  apply small m hm
  apply (Nat.le_div_iff_mul_le (by omega : 0<r+1)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right m high) h

end EP273.Distortion

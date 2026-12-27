import Projection

/-! A residue test incurs a distortion factor only when its visible modulus grows. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

def mark (m r x : Nat) := if x%m=r%m then 1 else 0

theorem wtTimes (l : List Nat) (f : Nat → Nat) (k : Nat) :
    wt l f * k = wt l (fun i => f i*k) := by
  induction l with
  | nil => simp [wt]
  | cons i l ih => rw [wt,Nat.add_mul,ih,wt]

theorem wtMark (s : List Nat) (x L m r : Nat) :
    wt s (fun j => mark m r (x+L*j)) =
      (s.filter (selected (fun _ => r) x L m)).length := by
  induction s with
  | nil => simp [wt]
  | cons i s ih =>
    rw [wt,ih,List.filter_cons]
    by_cases h : (x+L*i)%m=r%m <;> simp [mark,selected,h,Nat.add_comm]

theorem periodGcd (L m : Nat) (lp : 0<L) : period L m * L.gcd m = m := by
  apply Nat.mul_left_cancel lp
  rw [← Nat.mul_assoc,mulPeriod,Nat.mul_comm,Nat.gcd_mul_lcm]

theorem nestedGcd (L m q : Nat) : L.gcd ((L*q).gcd m) = L.gcd m := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _))
        (Nat.gcd_dvd_right _ _))

/-- The cylinder has either zero compatible children or at most q*g/g' of them. -/
theorem cylinderCount (a : RS) (x L m r : Nat) (u : Step) (lp : 0<L) (qp : 0<u.q) :
    wt (children a x L u) (fun j => mark ((L*u.q).gcd m) r (x+L*j)) * (L*u.q).gcd m
      ≤ mark (L.gcd m) r x * L.gcd m * u.q := by
  let b := (L*u.q).gcd m
  have h : b ∣ L*u.q := Nat.gcd_dvd_left _ _
  rw [wtMark]
  have e := oneClass (fun _ => r) x L b u.q lp qp h (children a x L u)
    (List.nodup_range.sublist List.filter_sublist) (fun _ g => (List.mem_filter.mp g).1)
  apply Nat.le_trans (Nat.mul_le_mul_right b e)
  have eq : L.gcd b = L.gcd m := nestedGcd _ _ _
  have pe := periodGcd L b lp
  rw [eq] at pe
  unfold contribution mark
  rw [eq]
  split
  · calc
      _ = u.q/period L b * (period L b * L.gcd m) := congrArg (u.q/period L b * ·) pe.symm
      _ ≤ 1 * L.gcd m * u.q := Nat.le_of_eq (by rw [← Nat.mul_assoc,Nat.div_mul_cancel (periodDiv lp h),Nat.one_mul,Nat.mul_comm])
  · simp

def adjust (L m : Nat) (u : Step) (w : Step → Nat) :=
  if (L*u.q).gcd m = L.gcd m then 1 else w u

theorem cylinderStep (a : RS) (x L m r : Nat) (u : Step) (lp : 0<L) (qp : 0<u.q) :
    let s := children a x L u
    u.share s.length * wt s (fun j => mark ((L*u.q).gcd m) r (x+L*j)) *
      (L*u.q).gcd m * adjust L m u Step.den ≤
    mark (L.gcd m) r x * L.gcd m * u.factor * adjust L m u Step.num := by
  let s := children a x L u
  dsimp only
  unfold adjust
  split
  next h =>
    rw [h,Nat.mul_one,Nat.mul_one]
    have k : s.length ≤ u.q := by
      have e : s.Sublist (List.range u.q) := List.filter_sublist
      simpa using e.length_le
    have sh : s.length * u.share s.length ≤ u.factor := by
      have := conserved u s.length k
      omega
    rw [sumConstant _ (mark (L.gcd m) r x) (by
      intro j _
      unfold mark
      rw [stay (Nat.gcd_dvd_left L m)])]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ sh)
    exact Nat.le_of_eq (by ac_rfl)
  next _ =>
    have h := Nat.mul_le_mul (Nat.min_le_left (u.num*common u.q)
      (u.factor/s.length)) (cylinderCount a x L m r u lp qp)
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right u.den h) _)
    · exact Nat.le_of_eq (by unfold Step.share; ac_rfl)
    · exact Nat.le_of_eq (by unfold Step.factor; ac_rfl)

/-- Unnormalized integral of a nonnegative test function after a sequence of steps. -/
def walk (a : RS) (x L : Nat) (f : Nat → Nat) : List Step → Nat
  | [] => f x
  | u::t =>
    let s := children a x L u
    u.share s.length * wt s (fun j => walk a (x+L*j) (L*u.q) f t)

def finish (L : Nat) : List Step → Nat
  | [] => L
  | u::t => finish (L*u.q) t

def tilt (m : Nat) (w : Step → Nat) (L : Nat) : List Step → Nat
  | [] => 1
  | u::t => adjust L m u w * tilt m w (L*u.q) t


theorem cylinderLocal (a : RS) (x L m r : Nat) (t : List Step) (lp : 0<L) (ok : legal L t) :
    walk a x L (mark ((finish L t).gcd m) r) t *
      ((finish L t).gcd m * tilt m Step.den L t) ≤
    mark (L.gcd m) r x * (L.gcd m * (scale t * tilt m Step.num L t)) := by
  induction t generalizing L x with
  | nil => simp [walk,finish,tilt,scale]
  | cons u t ih =>
    let s := children a x L u
    let P := L*u.q
    let R := (finish P t).gcd m
    let d := tilt m Step.den P t
    let n := tilt m Step.num P t
    let w := u.share s.length
    let A := adjust L m u Step.num
    let B := adjust L m u Step.den
    let f := fun j => walk a (x+L*j) P (mark R r) t
    let g := fun j => mark (P.gcd m) r (x+L*j)
    obtain ⟨qp,_,_,_,tail⟩ := ok
    have h : wt s f * (R*d) ≤ wt s g * (P.gcd m * (scale t * n)) := by
      rw [wtTimes,wtTimes]
      exact wtMono s _ _ (fun j _ => ih _ _ (Nat.mul_pos lp qp) tail)
    have z := cylinderStep a x L m r u lp qp
    change w * wt s f * (R * (B*d)) ≤ mark (L.gcd m) r x *
      (L.gcd m * (u.factor * scale t * (A*n)))
    calc
      _ = (w*B) * (wt s f * (R*d)) := by ac_rfl
      _ ≤ (w*B) * (wt s g * (P.gcd m * (scale t*n))) := Nat.mul_le_mul_left _ h
      _ = (w*wt s g * P.gcd m * B) * (scale t*n) := by ac_rfl
      _ ≤ (mark (L.gcd m) r x * L.gcd m * u.factor * A) * (scale t*n) :=
        Nat.mul_le_mul_right _ z
      _ = _ := by ac_rfl

def integral (a : RS) (l : List Nat) (L : Nat) (t : List Step) (f : Nat → Nat) :=
  wt (roots a l L) (fun x => walk a x L f t)

theorem rootsCount (a : RS) (l : List Nat) (L d r : Nat) (lp : 0<L) (dv : d ∣ L) :
    wt (roots a l L) (mark d r) * d ≤ L := by
  have h := projected (fun _ => r) 0 1 d L (by decide) lp (by simpa using dv)
    (roots a l L) (List.nodup_range.sublist List.filter_sublist)
    (fun _ g => (List.mem_filter.mp g).1)
  rw [← wtMark] at h
  simp only [Nat.one_mul,Nat.zero_add,period,Nat.lcm_one_left,Nat.div_one] at h
  exact Nat.le_trans (Nat.mul_le_mul_right d h) (Nat.le_of_eq (Nat.div_mul_cancel dv))

/-- Uniform cylinder bound for any list of positive period refinements. -/
theorem cylinder (a : RS) (l : List Nat) (L m r : Nat) (t : List Step)
    (lp : 0<L) (ok : legal L t) (dv : m ∣ finish L t) :
    integral a l L t (mark m r) * (m * tilt m Step.den L t) ≤
      L * (scale t * tilt m Step.num L t) := by
  have h : (finish L t).gcd m = m := Nat.gcd_eq_right dv
  have b := rootsCount a l L (L.gcd m) r lp (Nat.gcd_dvd_left _ _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right (scale t * tilt m Step.num L t) b)
  unfold integral
  rw [Nat.mul_assoc (wt _ (mark _ _)),wtTimes,wtTimes]
  apply wtMono
  intro x _
  have z := cylinderLocal a x L m r t lp ok
  rw [h] at z
  exact z
end EP273.Distortion

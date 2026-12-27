import Cylinder

/-! A second moment depending only on the moduli and the chosen refinement schedule. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem wtPlus (s : List Nat) (f g : Nat → Nat) :
    wt s (fun x => f x + g x) = wt s f + wt s g := by
  induction s with
  | nil => simp [wt]
  | cons i s ih => rw [wt,wt,wt,ih]; omega

theorem wtSwap (s t : List Nat) (f : Nat → Nat → Nat) :
    wt s (fun i => wt t (f i)) = wt t (fun j => wt s (fun i => f i j)) := by
  induction s with
  | nil => simp only [wt]; rw [sumConstant _ 0 (by simp),Nat.mul_zero]
  | cons i s ih => simp only [wt,ih,wtPlus]

theorem walkWt (a : RS) (x L : Nat) (t : List Step) (s : List Nat) (f : Nat → Nat → Nat) :
    walk a x L (fun y => wt s (fun i => f i y)) t = wt s (fun i => walk a x L (f i) t) := by
  induction t generalizing x L with
  | nil => simp [walk]
  | cons u t ih =>
    simp only [walk,ih]
    rw [wtSwap (children a x L u) s,Nat.mul_comm,wtTimes]
    apply congrArg (wt s)
    funext i
    exact Nat.mul_comm _ _

theorem integralWt (a : RS) (l : List Nat) (L : Nat) (t : List Step) (s : List Nat)
    (f : Nat → Nat → Nat) :
    integral a l L t (fun y => wt s (fun i => f i y)) =
      wt s (fun i => integral a l L t (f i)) := by
  simp only [integral,walkWt]
  exact wtSwap _ _ _

theorem walkTimes (a : RS) (x L : Nat) (t : List Step) (f : Nat → Nat) (k : Nat) :
    walk a x L (fun y => f y * k) t = walk a x L f t * k := by
  induction t generalizing x L with
  | nil => rfl
  | cons u t ih =>
    simp only [walk,ih]
    rw [Nat.mul_assoc,wtTimes]

theorem integralTimes (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (f : Nat → Nat) (k : Nat) :
    integral a l L t (fun y => f y * k) = integral a l L t f * k := by
  simp only [integral,walkTimes,wtTimes]

theorem walkMono (a : RS) (x L : Nat) (t : List Step) (f g : Nat → Nat)
    (h : ∀ y, f y ≤ g y) : walk a x L f t ≤ walk a x L g t := by
  induction t generalizing x L with
  | nil => exact h x
  | cons u t ih =>
    simp only [walk]
    exact Nat.mul_le_mul_left _ (wtMono _ _ _ (fun j _ => ih _ _))

theorem integralMono (a : RS) (l : List Nat) (L : Nat) (t : List Step) (f g : Nat → Nat)
    (h : ∀ y, f y ≤ g y) : integral a l L t f ≤ integral a l L t g :=
  wtMono _ _ _ (fun x _ => walkMono a x L t f g h)

theorem sameMod {x y m : Nat} (h : m ∣ x-y) (k : m ∣ y-x) : x%m=y%m := by
  rcases Nat.le_total x y with t|t
  · obtain ⟨i,e⟩ := k
    have r : y=x+m*i := by rw [← e,Nat.add_sub_of_le t]
    rw [r,Nat.add_mul_mod_self_left]
  · obtain ⟨i,e⟩ := h
    have r : x=y+m*i := by rw [← e,Nat.add_sub_of_le t]
    rw [r,Nat.add_mul_mod_self_left]

theorem jointMark (m n b c : Nat) :
    ∃ r, ∀ x, mark m b x * mark n c x ≤ mark (m.lcm n) r x := by
  by_cases e : ∃ r, r%m=b%m ∧ r%n=c%n
  · obtain ⟨r,hm,hn⟩ := e
    refine ⟨r,fun x => ?_⟩
    by_cases i : x%m=b%m
    · by_cases j : x%n=c%n
      · have u := i.trans hm.symm
        have v := j.trans hn.symm
        have k := sameMod (Nat.lcm_dvd (diff u) (diff v))
          (Nat.lcm_dvd (diff u.symm) (diff v.symm))
        simp [mark,i,j,k]
      · simp [mark,j]
    · simp [mark,i]
  · refine ⟨0,fun x => ?_⟩
    by_cases i : x%m=b%m
    · have j : x%n≠c%n := fun g => e ⟨x,i,g⟩
      simp [mark,j]
    · simp [mark,i]

theorem finishPos (L : Nat) (t : List Step) (lp : 0<L) (ok : legal L t) :
    0 < finish L t := by
  induction t generalizing L with
  | nil => exact lp
  | cons u t ih => exact ih _ (Nat.mul_pos lp ok.1) ok.2.2.2.2

theorem tiltPos (L m : Nat) (t : List Step) (ok : legal L t) :
    0 < tilt m Step.den L t := by
  induction t generalizing L with
  | nil => exact Nat.zero_lt_one
  | cons u t ih =>
    rw [tilt]
    apply Nat.mul_pos _ (ih _ ok.2.2.2.2)
    unfold adjust
    split
    · decide
    · exact ok.2.1

def room (L : Nat) (t : List Step) (d : Nat) :=
  L * (scale t * tilt d Step.num L t) / (d * tilt d Step.den L t)

theorem pairBound (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (m n b c : Nat) (lp : 0<L) (ok : legal L t)
    (hm : m ∣ finish L t) (hn : n ∣ finish L t) :
    integral a l L t (fun x => mark m b x * mark n c x) ≤ room L t (m.lcm n) := by
  obtain ⟨r,h⟩ := jointMark m n b c
  apply Nat.le_trans (integralMono a l L t _ _ h)
  have dv := Nat.lcm_dvd hm hn
  have pos := Nat.pos_of_dvd_of_pos dv (finishPos L t lp ok)
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos pos (tiltPos L _ t ok))).mpr
    (cylinder a l L _ r t lp ok dv)

def pairPrice (L : Nat) (t : List Step) (q m n : Nat) :=
  let P := finish L t
  room L t ((P.gcd m).lcm (P.gcd n)) * ((q/period P m)*(q/period P n))

theorem pairPriceLe (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (q m n : Nat) (lp : 0<L) (ok : legal L t) :
    integral a l L t (fun x => contribution a x (finish L t) q m *
      contribution a x (finish L t) q n) ≤ pairPrice L t q m n := by
  let P := finish L t
  let k := (q/period P m)*(q/period P n)
  have h := pairBound a l L t _ _ (a m) (a n) lp ok (Nat.gcd_dvd_left _ m)
    (Nat.gcd_dvd_left _ n)
  apply Nat.le_trans _ (Nat.mul_le_mul_right k h)
  rw [← integralTimes]
  apply integralMono
  intro x
  unfold contribution mark
  split <;> split <;> simp [k,P]

def second (L : Nat) (t : List Step) (u : Step) :=
  wt u.mods (fun m => wt u.mods (pairPrice L t u.q m))

theorem wtSquare (s : List Nat) (f : Nat → Nat) :
    wt s f * wt s f = wt s (fun m => wt s (fun n => f m * f n)) := by
  rw [wtTimes]
  apply congrArg (wt s)
  funext i
  rw [Nat.mul_comm,wtTimes]
  apply congrArg (wt s)
  funext j
  exact Nat.mul_comm _ _

theorem secondMoment (a : RS) (l : List Nat) (L : Nat) (t : List Step) (u : Step)
    (lp : 0<L) (ok : legal L t) (qp : 0<u.q) (dv : ∀ m ∈ u.mods, m ∣ finish L t * u.q) :
    integral a l L t (fun x => load a x (finish L t) u * load a x (finish L t) u) ≤
      second L t u := by
  have g := finishPos L t lp ok
  have al : u.mods.all (fun m => decide (m ∣ finish L t*u.q)) :=
    List.all_eq_true.mpr (fun m hm => decide_eq_true (dv m hm))
  simp only [load,g,qp,al,and_self,if_true,wtSquare]
  rw [integralWt]
  apply wtMono
  intro m _
  rw [integralWt]
  exact wtMono _ _ _ (fun n _ => pairPriceLe a l L t u.q m n lp ok)

end EP273.Distortion

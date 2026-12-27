import Budget

/-! Any classes held back must absorb the mass surviving a partial distortion argument. -/
namespace EP273.Distortion
set_option autoImplicit false

def last (e : List Nat) : Step := ⟨1,1,1,e⟩

theorem finishLabels (t : List Step) (e : List Nat) :
    labels (t ++ [last e]) = labels t ++ e := by
  induction t with
  | nil => simp [last,labels]
  | cons u t ih => simp [labels,ih]

theorem finishLegal (L : Nat) (t : List Step) (e : List Nat) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) : legal L (t ++ [last e]) := by
  induction t generalizing L with
  | nil => simpa [last,legal,finish] using dv
  | cons u t ih => exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ih _ ok.2.2.2.2 dv⟩

theorem singleFee (a : RS) (x L : Nat) (e : List Nat) :
    (last e).cost (children a x L (last e)).length ≤ wt e (fun m => mark m (a m) x) := by
  have bound (l : List Nat) (h : away a l x = false) :
      1 ≤ wt l (fun m => mark m (a m) x) := by
    induction l with
    | nil => simp [away] at h
    | cons m s ih =>
      rw [wt]
      by_cases g : x%m=a m%m
      · simp [mark,g]
      · have j : away a s x = false := by simpa [away,g] using h
        exact Nat.le_trans (ih j) (Nat.le_add_left _ _)
  cases r : away a e x with
  | true => simp [children,Step.cost,last,show List.range 1=[0] from rfl,r]
  | false =>
    simpa [children,Step.cost,last,show List.range 1=[0] from rfl,r,common] using bound e r

def reserve (L : Nat) (t : List Step) (e : List Nat) := wt e (room L t)

theorem terminalMass (a : RS) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (ok : legal L t) (dv : ∀ m ∈ e, m ∣ finish L t) :
    integral a l L t (fun x => (last e).cost (children a x (finish L t) (last e)).length) ≤
      reserve L t e := by
  apply Nat.le_trans (integralMono a l L t _ _ (fun x => singleFee a x (finish L t) e))
  rw [integralWt]
  apply wtMono
  intro m hm
  have hp := Nat.pos_of_dvd_of_pos (dv m hm) (finishPos L t lp ok)
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp (tiltPos L _ t ok))).mpr
    (cylinder a l L m (a m) t lp ok (dv m hm))

theorem holdBack (a : RS) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (start : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) (cv : covers a (l ++ (labels t ++ e))) :
    missed a l L * scale t ≤ totalLoss a l L t + reserve L t e := by
  rw [← finishLabels] at cv
  have b := coverLoss a l L (t ++ [last e]) start (finishLegal L t e ok dv) cv
  change totalLoss _ _ _ _ = _ at b
  rw [totalSnoc,scaleSnoc,show (last e).factor=1 by rfl,Nat.mul_one,Nat.mul_one] at b
  rw [← b]
  exact Nat.add_le_add_left (terminalMass a l L t e lp ok dv) _

theorem holdBackZ (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (start : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) (cv : coversZ a (l ++ (labels t ++ e))) :
    let w := fun m => (a m % (m : Int)).toNat
    missed w l L * scale t ≤ totalLoss w l L t + reserve L t e :=
  holdBack _ l L t e lp start ok dv (restrictNat a _ cv)

theorem gapReserve (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (start : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) (cv : coversZ a (l ++ (labels t ++ e)))
    (lower : 12*L ≤ 125*missed (fun m => (a m % (m : Int)).toNat) l L)
    (upper : 10^14*totalLoss (fun m => (a m % (m : Int)).toNat) l L t ≤
      9325233976591*(L*scale t)) :
    274766023409*(L*scale t) ≤ 10^14*reserve L t e := by
  have h := holdBackZ a l L t e lp start ok dv cv
  dsimp only at h
  have b := Nat.mul_le_mul_right (scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 125] at b
  omega

end EP273.Distortion

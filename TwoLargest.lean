import Pairs

/-! The two largest live cells bound a whole group of classes with a common projection. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

def high (a : RS) (d r : Nat) (f : Nat → Nat) (m : Nat) :=
  if a m%d=r%d then f m else 0
def low (a : RS) (d r : Nat) (f : Nat → Nat) (m : Nat) :=
  if a m%d=r%d then 0 else f m

theorem sumSplit (a : RS) (d r : Nat) (f : Nat → Nat) (l : List Nat) :
    wt l f = wt l (high a d r f) + wt l (low a d r f) := by
  induction l with
  | nil => simp [wt]
  | cons m l ih =>
    rw [wt,wt,wt,ih]
    unfold high low
    split <;> omega

theorem capTwo (U V Q A B : Nat) (ord : V ≤ U) :
    min Q A * U + B * V ≤ min Q (A+B) * U + (A+B-Q)*V := by
  by_cases e : A+B≤Q
  · have t := Nat.mul_le_mul_left B ord
    rw [Nat.min_eq_right (show A≤Q by omega),Nat.min_eq_right e,Nat.add_mul]
    omega
  · rw [Nat.min_eq_left (by omega : Q≤A+B)]
    by_cases g : A≤Q
    · rw [Nat.min_eq_right g]
      have z := Nat.mul_le_mul_left (Q-A) ord
      rw [Nat.sub_mul,Nat.sub_mul] at z
      rw [Nat.sub_mul,Nat.add_mul]
      have w := Nat.mul_le_mul_right U g
      omega
    · rw [Nat.min_eq_left (by omega : Q≤A)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right V (by omega)) _

theorem capPoint (a : RS) (d r x Q : Nat) (f : Nat → Nat) (l : List Nat) :
    min Q (wt l (fun m => mark d (a m) x * f m)) ≤
      mark d r x * min Q (wt l (high a d r f)) +
      wt l (fun m => mark d (a m) x * low a d r f m) := by
  by_cases e : x%d=r%d
  · have g : (fun m => mark d (a m) x * f m) = high a d r f := by
      funext m
      by_cases h : a m%d=r%d
      · simp [mark,high,h,e]
      · simp [mark,high,h,e,Ne.symm h]
    rw [g,show mark d r x=1 by simp [mark,e],Nat.one_mul]
    exact Nat.le_add_right _ _
  · apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply wtMono
    intro m _
    by_cases h : a m%d=r%d
    · simp [mark,e,h]
    · simp [low,h]

/-- U and V may be upper bounds on the two largest loads, with ties allowed.
The function f counts covered lifts per compatible position. -/
theorem twoLargest (a : RS) (d r Q U V : Nat) (f : Nat → Nat) (l s : List Nat)
    (ord : V≤U) (one : wt s (mark d r) ≤ U)
    (two : ∀ m ∈ l, a m%d≠r%d → wt s (mark d (a m)) ≤ V) :
    wt s (fun x => min Q (wt l (fun m => mark d (a m) x * f m))) ≤
      min Q (wt l f) * U + (wt l f - Q)*V := by
  apply Nat.le_trans (wtMono _ _ _ (fun x _ => capPoint a d r x Q f l))
  rw [wtPlus,← wtTimes,wtSwap s l,sumSplit a d r f l]
  apply Nat.le_trans _ (capTwo _ _ _ _ _ ord)
  apply Nat.add_le_add
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ one
  · rw [wtTimes l]
    apply wtMono
    intro m hm
    rw [← wtTimes,Nat.mul_comm]
    by_cases h : a m%d=r%d
    · simp [low,h]
    · exact Nat.mul_le_mul_left _ (two m hm h)

def taken (a : RS) (l : List Nat) (L Q x : Nat) :=
  Q - ((List.range Q).filter (fun j => away a l (x+L*j))).length

theorem takenBound (a : RS) (l : List Nat) (L Q d x : Nat) (lp : 0<L) (qp : 0<Q)
    (dv : ∀ m ∈ l, m ∣ L*Q) (proj : ∀ m ∈ l, L.gcd m=d) :
    taken a l L Q x ≤ min Q (wt l (fun m => mark d (a m) x * (Q/period L m))) := by
  have k := manyClasses a x L Q lp qp l (List.range Q) dv List.nodup_range (fun _ g => g)
  rw [List.length_range] at k
  have z : taken a l L Q x ≤ wt l (contribution a x L Q) := by unfold taken; omega
  refine Nat.le_min.mpr ⟨Nat.sub_le _ _,Nat.le_trans z ?_⟩
  apply wtMono
  intro m hm
  simp only [contribution,proj m hm,mark]
  split <;> simp

theorem projectionGroup (a : RS) (l s : List Nat) (L Q d r U V : Nat)
    (lp : 0<L) (qp : 0<Q) (dv : ∀ m ∈ l, m ∣ L*Q)
    (proj : ∀ m ∈ l, L.gcd m=d)
    (ord : V≤U) (one : wt s (mark d r) ≤ U)
    (two : ∀ m ∈ l, a m%d≠r%d → wt s (mark d (a m)) ≤ V) :
    let z := wt l (fun m => Q/period L m)
    wt s (taken a l L Q) ≤ min Q z * U + (z-Q)*V := by
  apply Nat.le_trans (wtMono _ _ _ (fun x _ => takenBound a l L Q d x lp qp dv proj))
  exact twoLargest a d r Q U V _ l s ord one two

end EP273.Distortion

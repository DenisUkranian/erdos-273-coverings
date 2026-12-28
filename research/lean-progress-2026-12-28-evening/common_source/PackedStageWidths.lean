import PackedStageBudgets

/-! All word-width obligations of the compressed E/D update follow
from lane budgets and the actual finite masks. -/
namespace EP273.PackedStageWidths
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageSound
open EP273.PackedStageBudgets
set_option autoImplicit false

theorem pack_width (b : Nat) (xs : List Nat) (h : ∀ x∈xs,x<2^b) :
    pack b xs<2^(b*xs.length) := by
  induction xs with
  | nil=>simp [pack]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    unfold pack
    have hh:=Nat.mul_le_mul_left (2^b) (show pack b xs+1≤2^(b*xs.length) from by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm (2^(b*xs.length)) (2^b)]
    omega

theorem sum_width (Ps : List Nat) (b n : Nat) (hb : 0<b)
    (hP : ∀ P∈Ps,P<2^(b*n))
    (hBudget : ∀ j<n,wt Ps (fun P=>digit P b j)<2^b) :
    wt Ps (fun P=>P)<2^(b*n) := by
  rw [pack_sum_unpack Ps b n hb hP]
  have h:=pack_width b ((List.range n).map (fun j=>wt Ps (fun P=>digit P b j))) (by
    intro v hv
    obtain ⟨j,hj,he⟩:=List.mem_map.mp hv
    rw [←he]
    exact hBudget j (List.mem_range.mp hj))
  simpa using h

theorem closedMask_width (total small big : Nat) (h : small≤big) :
    ((2^total-1)/(2^big-1))*(2^small-1)<2^total := by
  have hh : 2^small-1≤2^big-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1
  calc
    _ ≤ ((2^total-1)/(2^big-1))*(2^big-1) := Nat.mul_le_mul_left _ hh
    _ ≤ 2^total-1 := Nat.div_mul_le_self _ _
    _ < 2^total := by have h0:=Nat.two_pow_pos total; omega

theorem rowRound_width_D (x : PackedRow) (a : Nat) :
    (rowRound x a).D<2^(128*lanes) := by
  unfold rowRound fastFloorMask
  exact Nat.and_lt_two_pow _ (closedMask_width _ _ _ (by decide))

theorem rowRound_width_E (x : PackedRow) (a s : Nat) :
    (rowRound x a).E s<2^(128*lanes) := by
  unfold rowRound fastFloorMask
  exact Nat.and_lt_two_pow _ (closedMask_width _ _ _ (by decide))

theorem fastAxis_width (P b stride k : Nat) (hk : 0<k) :
    fastAxisRotate P b lanes stride k<2^(b*lanes) := by
  have hlow : fastAxisLow b lanes stride k<2^(b*lanes) := by
    unfold fastAxisLow
    apply closedMask_width
    have hh:=Nat.mul_le_mul_left (b*stride) (show 1≤k from by omega)
    simpa using hh
  have hhigh : fastAxisHigh b lanes stride k<2^(b*lanes) := by
    unfold fastAxisHigh
    exact Nat.xor_lt_two_pow (by have h0:=Nat.two_pow_pos (b*lanes); omega) hlow
  unfold fastAxisRotate
  exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hhigh) (Nat.and_lt_two_pow _ hlow)

theorem repeat_width (P b : Nat) (a : Axis) (count : Nat)
    (hP : P<2^(b*lanes)) (hk : 0<a.len) : rotateRepeat P b a count<2^(b*lanes) := by
  cases count with
  | zero=>exact hP
  | succ t=>exact fastAxis_width _ _ _ _ hk

theorem specs_width (P b : Nat) (zs : List Spec)
    (hP : P<2^(b*lanes)) (hv : ∀ z∈zs,validSpec z) :
    applySpecs P b zs<2^(b*lanes) := by
  induction zs generalizing P with
  | nil=>exact hP
  | cons z zs ih=>
    unfold applySpecs
    exact ih _ (repeat_width P b z.a z.count hP (hv z (by simp)).2.1)
      (fun v vv=>hv v (by simp [vv]))

theorem wheel_width (P b x : Nat) (hP : P<2^(b*lanes)) :
    wheelMultiply P b x<2^(b*lanes) :=
  specs_width P b _ hP (wheelSpecs_valid _)

theorem route_E_width (x : PackedRow) (q j s : Nat)
    (hE : ∀ t<16,x.E t<2^(128*lanes)) (hs : s<16) :
    (route x q j).E s<2^(128*lanes) := by
  unfold route
  by_cases h : j=0
  · rw [if_pos h]
    exact hE s hs
  · rw [if_neg h]
    apply wheel_width
    exact mask_width _ _ _ _ (hE 0 (by decide))

theorem route_D_width (x : PackedRow) (q j : Nat)
    (hD : x.D<2^(128*lanes)) (hE : ∀ t<16,x.E t<2^(128*lanes))
    (hB : ∀ i<lanes,wt (ecandidates x q j) (fun P=>digit P 128 i)<2^128) :
    (route x q j).D<2^(128*lanes) := by
  unfold route
  by_cases h : j=0
  · rw [if_pos h]
    exact hD
  · rw [if_neg h]
    apply wheel_width
    exact sum_width _ _ _ (by decide) (candidate_width _ _ _ hD hE) hB

#print axioms pack_width
#print axioms sum_width
#print axioms rowRound_width_D
#print axioms wheel_width
#print axioms route_E_width
#print axioms route_D_width
end EP273.PackedStageWidths

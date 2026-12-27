import Distortion
import SupportSize
/-! End of the conditional sixteen-prime calculation. Inputs are in billionths.
No tree bound or numerical transfer inequality is assumed as an axiom. -/
namespace EP273.Support
open Marriage Distortion
set_option autoImplicit false
set_option maxHeartbeats 5000000

def latePrices : List Nat :=
  [236777,236311,209969,204118,198064,193775,184757,183801,
   176499,175532,169944,169205,168680,168542,168128]

def refund (d : Nat) := min (237000*d) (157000*d+390000)
def allowance (d : Nat) :=
  if d ≤ 1 then (latePrices.take (d+1)).sum + 198190
  else (latePrices.take (d+2)).sum

theorem priceTable : ∀ d : Fin 14, allowance d ≤ refund d + 434967 := by decide +kernel

theorem exactThreshold :
    num173*1000000000 + 435162*den173 < 123815000*den173 := by decide +kernel

theorem compareCharges (d : Nat) (hd : d≤13) :
    num173*1000000000 + (allowance d + 195)*den173 <
      (123815000 + refund d)*den173 := by
  have t : allowance d + 195 ≤ 435162 + refund d := by
    have a : allowance d ≤ refund d + 434967 := priceTable ⟨d,by omega⟩
    omega
  have w := Nat.mul_le_mul_right den173 t
  rw [Nat.add_mul 435162] at w
  rw [Nat.add_mul 123815000]
  have := exactThreshold
  omega

def missing (ps : List Nat) := 13-(ps.filter (fun n => decide (n≤173))).length

/-- A comparison for an actual extension, with both sides in common units.
A positive multiplier permits rational credits. -/
def Comparison (ps : List Nat) (w : RS) (l : List Nat) (L : Nat)
    (t : List Step) (unit credit : Nat) : Prop :=
  let d := missing ps
  let Z := L * Distortion.scale t * unit
  let U := missed w l L * Distortion.scale t * unit
  let V := wt (roots w l L) (fun x => loss w x L t) * unit
  0 < L ∧ 0 < unit ∧
  123815000 * Z ≤ 1000000000 * U + credit ∧
  (1000000000 * V + credit + refund d * Z) * den173 ≤
    (num173*1000000000 + allowance d * den173) * Z

theorem comparisonExcludes (ps : List Nat) (w : RS) (l : List Nat)
    (L : Nat) (t : List Step) (unit credit : Nat)
    (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (h : Comparison ps w l L t unit credit) : ¬ covers w (l ++ labels t) := by
  intro cv
  simp only [Comparison] at h
  rw [coverLoss _ _ _ _ dv ok cv] at h
  obtain ⟨p,q,lo,hi⟩ := h
  let Z := L * Distortion.scale t * unit
  have z : 0 < Z := Nat.mul_pos (Nat.mul_pos p (scalePos L t ok)) q
  have low := Nat.le_trans (Nat.mul_le_mul_right den173
    (Nat.add_le_add_left lo (refund (missing ps)*Z))) (by
      rw [Nat.add_comm (refund (missing ps)*Z)]
      exact hi)
  have t0 := compareCharges (missing ps) (Nat.sub_le _ _)
  have strict : num173*1000000000 + allowance (missing ps)*den173 <
      (123815000+refund (missing ps))*den173 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right den173 (by omega)) _) t0
  have bad := Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right strict z)
  apply bad
  rw [Nat.mul_right_comm (123815000 + refund (missing ps)),Nat.add_mul,
    Nat.add_comm (123815000 * Z)]
  exact low

/-- External inputs. The normalized cover may reorder the original list and
add small moduli. The selected primes must still occur in the original subcover. -/
def Transfer (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ (∀ q ∈ ps, prime q ∧ 103 < q) ∧
      (∀ q ∈ ps, ∃ m ∈ s, q ∣ m) ∧
      (ps.length ≤ 15 →
       ∃ (w : RS) (head : List Nat) (L : Nat) (t : List Step) (unit credit : Nat),
         (∀ m ∈ head, m ∣ L) ∧ legal L t ∧ covers w (head ++ labels t) ∧
          Comparison ps w head L t unit credit)

theorem sixteen (a : Nat → Int) (l : List Nat) (tr : Transfer a l) :
    CountHypothesis a l 16 := by
  intro s sub nd cv irr
  obtain ⟨ps,np,ok,active,external⟩ := tr s sub nd cv irr
  refine ⟨ps,np,ok,active,Nat.lt_of_not_ge ?_⟩
  intro few
  obtain ⟨w,head,L,t,u,c,dv,valid,cover,h⟩ := external few
  exact comparisonExcludes ps w head L t u c dv valid h cover

theorem moduliFromTransfer (a : Nat → Int) (l : List Nat)
    (nd : l.Nodup) (cv : coversZ a l) (tr : Transfer a l) :
    2359 ≤ (l.filter large).length :=
  fromSixteen _ _ nd cv (sixteen _ _ tr)
end EP273.Support

import Remainder
import Threshold

/-! Two comparisons at Q = 2^52. The product estimates and construction
of the charge trace are external. There is no bound on trace length. -/
namespace EP273.Finite
open Distortion
set_option autoImplicit false

theorem split (a : RS) (u v : List Nat) (L : Nat)
    (pos : ∀ m ∈ v, 0<m) (div : ∀ m ∈ v, m ∣ L) :
    missed a u L ≤ missed a (u ++ v) L + wt v (fee L) := by
  let s := (List.range L).filter (away a u)
  let p := fun x => v.any (fun m => decide (x%m = a m%m))
  have nd : s.Nodup := List.nodup_range.sublist List.filter_sublist
  have h : (s.filter p).length ≤ wt v (fee L) := by
    apply unionFee a _ _ _ (nd.sublist List.filter_sublist)
    · intro x hx
      exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    · exact pos
    · exact div
    · intro x hx
      obtain ⟨m,hm,e⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      exact ⟨m,hm,of_decide_eq_true e⟩
  have g : (free s p).length ≤ missed a (u ++ v) L := by
    apply lenSub _ _ (nd.sublist List.filter_sublist)
    intro x hx
    obtain ⟨t,k⟩ := List.mem_filter.mp hx
    obtain ⟨z,j⟩ := List.mem_filter.mp t
    refine List.mem_filter.mpr ⟨z,List.all_eq_true.mpr ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with r|r
    · exact List.all_eq_true.mp j m r
    · have f : p x = false := by simpa using k
      simpa using List.any_eq_false.mp f m r
  exact Nat.le_trans (del s p) (Nat.add_le_add g h)

theorem beyond (qs : List Nat) (w : Nat) (s : List Gap.Entry)
    (sort : qs.Pairwise (· < ·)) (valid : Gap.traceAfter (2^52) w qs s) :
    20*(2^52-30030)*Gap.bill s ≤ 27*w :=
  Gap.unboundedAfter _ (by decide) qs w s sort valid _ rfl (by decide)

/-- The large-size contribution is charged by a reciprocal sum on the
initial period. The remaining prime steps use a scaled charge trace. -/
theorem almost (a : Nat → Int) (small wide : List Nat) (L : Nat) (t : List Step)
    (pos : ∀ m ∈ wide, 0<m) (dv : ∀ m ∈ small ++ wide, m ∣ L) (ok : legal L t)
    (cv : coversZ a ((small ++ wide) ++ labels t))
    (sizes : 2^64 * wt wide (fee L) ≤ 400189488 * L)
    (qs : List Nat) (w D : Nat) (s : List Gap.Entry) (dp : 0<D)
    (sort : qs.Pairwise (· < ·)) (valid : Gap.traceAfter (2^52) w qs s)
    (initial : w ≤ 1552014 * (L * Distortion.scale t * D))
    (prices : totalLoss (fun m => (a m % (m : Int)).toNat) (small ++ wide) L t * D ≤
      Gap.bill s) :
    10^15 * missed (fun m => (a m % (m : Int)).toNat) small L ≤ 486928 * L := by
  let r := fun m => (a m % (m : Int)).toNat
  have h := split r small wide L pos (fun m hm => dv m (List.mem_append_right _ hm))
  unfold totalLoss at prices
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at prices
  have y := beyond qs w s sort valid
  have z : 10^15 * missed r (small ++ wide) L * (Distortion.scale t * D) ≤
      465233 * L * (Distortion.scale t * D) := by
    rw [Nat.mul_assoc (10^15), Nat.mul_assoc 465233, ← Nat.mul_assoc (missed r (small ++ wide) L), ← Nat.mul_assoc L]
    change missed r (small ++ wide) L * Distortion.scale t * D ≤ Gap.bill s at prices
    omega
  have f := Nat.le_of_mul_le_mul_right z (Nat.mul_pos (scalePos _ _ ok) dp)
  change 10^15 * missed r small L ≤ 486928 * L
  omega

/-- Any 7-smooth lower bound of 481/5000 suffices for the finite count
if the small part is charged with the indicated excess and both remainders
have their respective product bounds. -/
theorem many (n mass den short sizes huge : Nat) (pos : 0<den)
    (lower : 481*den ≤ 5000*mass) (loss : mass ≤ short + sizes + huge)
    (bill : 10^15*short ≤ (85725735310020 + 800000000*n)*den)
    (h : 2^64*sizes ≤ 624138580071*den)
    (qs : List Nat) (w D : Nat) (s : List Gap.Entry) (dp : 0<D)
    (sort : qs.Pairwise (· < ·)) (valid : Gap.traceAfter (2^52) w qs s)
    (initial : w ≤ 611384528 * (den * D)) (prices : huge * D ≤ Gap.bill s) :
    13093 ≤ n := by
  have y := beyond qs w s sort valid
  have z : 10^15 * huge * D ≤ 183268759 * den * D := by
    rw [Nat.mul_assoc,Nat.mul_assoc 183268759]
    omega
  have f := Nat.le_of_mul_le_mul_right z dp
  by_cases e : n ≤ 13092
  · have j := Nat.mul_le_mul_right den (Nat.add_le_add_left (Nat.mul_le_mul_left 800000000 e)
      85725735310020)
    omega
  omega

end EP273.Finite

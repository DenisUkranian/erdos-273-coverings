import LabelLoad273
import PrimeAnnularProduct

/-!
The arbitrary-prime-axis annular product theorem is instantiated with
the actual canonical preceding stages. Each cylinder's exponent is a
divisor exponent of its actual gcd sub-modulus. Consequently the numeric
source may bound the independent model valuation law; no unsupported
independence assumption is made about the original covering residues.
-/
namespace EP273.Literal
open EP273.Reduction EP273.PrimePowerCoordinates EP273.Sequential EP273.ConditionalHinge
set_option autoImplicit false

theorem canonical_current_gcd (xs : List Class) (ds : List Nat)
    (before post : List AxisSpec) (current : AxisSpec) (j : Nat) :
    (((familyLabels xs ds (before++current::post)).subModuli j).drop post.length).headD 1 =
      ((familyLabels xs ds (before++current::post)).cls j).modulus.gcd current.n := by
  unfold familyLabels canonicalLabels
  simp only
  rw [←List.map_drop,frameDims_stage_drop]
  rfl

/-- An actual axis factor has one exact exponent e≤H and residue reduced
modulo p^e. Its gate is valid on every point of the coordinate. -/
theorem actual_primeAxis (xs : List Class) (ds : List Nat)
    (before post : List AxisSpec) (current : AxisSpec) (p H : Nat)
    (hp : PrimeN p) (hn : current.n=p^H)
    (hc : current.den≤current.cap) (hcp : current.cap≤current.den*p) :
    let as := before++current::post
    let L := familyLabels xs ds as
    ∃ a : PrimeAxis Nat, a.stage=makeStage L as.length post.length current ∧
      a.axis=⟨makeStage L as.length post.length current,
        fun j y => eventAt L post.length j y⟩ := by
  classical
  let as := before++current::post
  let L := familyLabels xs ds as
  let s := makeStage L as.length post.length current
  let g := fun j : Nat => ((L.subModuli j).drop post.length).headD 1
  have hD : ∀ j,g j∣p^H := by
    intro j
    unfold g L as
    rw [canonical_current_gcd,←hn]
    exact Nat.gcd_dvd_right _ _
  let exp := fun j : Nat => Classical.choose (prime_power_divisor p H (g j) hp (hD j))
  have he : ∀ j,exp j≤H := fun j =>
    (Classical.choose_spec (prime_power_divisor p H (g j) hp (hD j))).1
  have hpow : ∀ j,g j=p^(exp j) := fun j =>
    (Classical.choose_spec (prime_power_divisor p H (g j) hp (hD j))).2
  let res := fun j : Nat => (L.cls j).residue%(p^(exp j))
  let a : PrimeAxis Nat := {
    stage := s
    p := p
    H := H
    exp := exp
    res := res
    hn := hn
    he := he
    hr := fun j => Nat.mod_lt _ (Nat.pow_pos (by have h := hp.1; omega))
    hp := by have h := hp.1; omega
    hc := hc
    hcp := hcp
  }
  refine ⟨a,rfl,?_⟩
  unfold PrimeAxis.axis a
  congr 1
  funext j y
  unfold eventAt
  change decide (y%(p^exp j)=res j)=decide (y%(g j)=(L.cls j).residue%(g j))
  simp [res,hpow]

def IsPrimeSpec (a : AxisSpec) : Prop :=
  ∃ p H, PrimeN p ∧ a.n=p^H ∧ a.den≤a.cap ∧ a.cap≤a.den*p

/-- Construct a full annular-axis representation of any consecutive
sublist of actual stages. The offset matches the later suffix count
in the full chronological order. -/
theorem primeAxis_interval (xs : List Class) (ds : List Nat)
    (before middle after : List AxisSpec)
    (hprime : ∀ a∈middle,IsPrimeSpec a) :
    let as := before++middle++after
    let L := familyLabels xs ds as
    ∃ A : List (PrimeAxis Nat), A.map PrimeAxis.axis=
      makeAlignedAxes L as.length after.length middle := by
  induction middle generalizing before with
  | nil => exact ⟨[],rfl⟩
  | cons current ms ih =>
    let as := before++current::ms++after
    let L := familyLabels xs ds as
    obtain ⟨p,H,hp,hn,hc,hcp⟩ := hprime current (by simp)
    obtain ⟨a,_,ha⟩ := actual_primeAxis xs ds before (ms++after) current p H hp hn hc hcp
    obtain ⟨A,hA⟩ := ih (before++[current]) (fun a ha => hprime a (by simp [ha]))
    have hfull : (before++[current])++ms++after=as := by simp [as,List.append_assoc]
    change A.map PrimeAxis.axis =
      makeAlignedAxes (familyLabels xs ds ((before++[current])++ms++after))
        ((before++[current])++ms++after).length after.length ms at hA
    rw [hfull] at hA
    have hfull' : before++current::(ms++after)=as := by simp [as,List.append_assoc]
    change a.axis=
      ⟨makeStage (familyLabels xs ds (before++current::(ms++after)))
        (before++current::(ms++after)).length (ms++after).length current,
        fun j y => eventAt (familyLabels xs ds (before++current::(ms++after)))
          (ms++after).length j y⟩ at ha
    have hidx : (ms++after).length=after.length+ms.length := by simp [Nat.add_comm]
    rw [hfull',hidx] at ha
    refine ⟨a::A,?_⟩
    change (a.axis :: A.map PrimeAxis.axis)=makeAlignedAxes L as.length after.length (current::ms)
    rw [ha,hA]
    rfl

/-- Actual earlier-stage conditional charge dominated by product-law
integral, in its exact common normalized denominator. The right-side
expression is now precisely the one fed to the source's low/high
coefficient upper-bound algorithms. -/
theorem actual_stage_annular_bound (xs : List Class) (ds : List Nat)
    (before after : List AxisSpec) (current : AxisSpec) (r : State)
    (hprime : ∀ a∈before,IsPrimeSpec a) :
    let as := before++current::after
    let L := familyLabels xs ds as
    let A := makeAlignedAxes L as.length (after.length+1) before
    let s := makeStage L as.length after.length current
    let P := baseEvent L (after.length+1+before.length)
    ∃ aps : List (PrimeAxis Nat), aps.map PrimeAxis.axis=A ∧
      modelDen aps*charge (advanceAxes r A) s ≤
        (runScale r (aps.map (fun a=>a.stage)) * s.multiple (advanceAxes r A).xs)*
        integral r P (annularProduct aps (chargeExpr s)) := by
  let as := before++current::after
  let L := familyLabels xs ds as
  let A := makeAlignedAxes L as.length (after.length+1) before
  let s := makeStage L as.length after.length current
  let P := baseEvent L (after.length+1+before.length)
  obtain ⟨aps,hA⟩ := primeAxis_interval xs ds [] before (current::after) hprime
  change aps.map PrimeAxis.axis =
    makeAlignedAxes (familyLabels xs ds ([]++before++current::after))
      ([]++before++current::after).length (current::after).length before at hA
  have hhA : aps.map PrimeAxis.axis=A := by simpa [A,L,as] using hA
  refine ⟨aps,hhA,?_⟩
  have hAlign := normalized_prime_alignment r aps P (chargeExpr s)
  rw [hhA] at hAlign
  have hactive : ∀ j x,x∈(advanceAxes r A).xs → extendAxes P A j x=s.active x j := by
    intro j x hx
    exact extend_constructed_exact L as.length (after.length+1) r before j x hx
  have hInt : integral (advanceAxes r A) (fun j z => s.active z j) (chargeExpr s)=
      integral (advanceAxes r A) (extendAxes P A) (chargeExpr s) := by
    unfold integral evaluate
    apply wt_congr
    intro x hx
    congr 1
    apply eval_congr
    intro j
    rw [hactive j x hx]
  change modelDen aps*charge (advanceAxes r A) s≤
    (runScale r (aps.map (fun a => a.stage))*s.multiple (advanceAxes r A).xs)*
      integral r P (annularProduct aps (chargeExpr s))
  rw [charge_as_integral,hInt]
  have hmul := Nat.mul_le_mul_left (s.multiple (advanceAxes r A).xs) hAlign
  calc
    _ = s.multiple (advanceAxes r A).xs*(modelDen aps*
      integral (advanceAxes r A) (extendAxes P A) (chargeExpr s)) := by ac_rfl
    _ ≤ s.multiple (advanceAxes r A).xs*
      (runScale r (aps.map (fun a => a.stage))*integral r P (annularProduct aps (chargeExpr s))) := hmul
    _ = _ := by ac_rfl

end EP273.Literal

#print axioms EP273.Literal.actual_primeAxis
#print axioms EP273.Literal.primeAxis_interval
#print axioms EP273.Literal.actual_stage_annular_bound

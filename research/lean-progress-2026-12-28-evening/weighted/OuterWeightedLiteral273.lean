import OuterLiteralEvents273
import OuterWeightedSat273
namespace EP273.CliqueLLL
set_option autoImplicit false

/-- Literal source data needed for the saturation theorem; all probability
identities are obtained from the independent finite Cartesian measure.
Only cap inequalities and numerical saturation budgets remain premises. -/
structure weighted_LiteralSatData where
  literal : LiteralEvents
  events : List Nat
  tNum : Nat→Nat
  tDen : Nat→Nat
  partnerDen : Nat→Nat
  partnerWeight : Nat→Nat→Nat
  supportND : ∀ e,(literal.support e).Nodup
  supportNE : ∀ e∈events,literal.support e≠[]
  realCoords : ∀ p y,y∈literal.realAtoms p→p∈literal.space.coords
  coordMassPos : ∀ p,0<coordMass literal.space p
  tDenPos : ∀ p,0<tDen p
  tDenLE : ∀ p,tDen p≤tNum p
  partnerDenPos : ∀ p,0<partnerDen p
  partnerBudget : ∀ e∈events,∀ p∈literal.support e,
    literalPartnerMass literal e p*prod tNum ((literal.support e).erase p)*partnerDen p≤
      totalMass literal.space literal.space.coords*prod tDen ((literal.support e).erase p)*partnerWeight e p
  saturation : ∀ F,F.Nodup→(∀ e∈F,e∈events)→∀ p,
    nsum (fun y=>literal.space.weight p y*min (partnerDen p)
      (nsum (fun e=>if localGate literal e p y then partnerWeight e p else 0)
        (clique literal.support p F))) (literal.realAtoms p)*tNum p≤
      partnerDen p*coordMass literal.space p*(tNum p-tDen p)

def weighted_literalSatModel (D : weighted_LiteralSatData) : weighted_SatModel where
  events := D.events
  support := D.literal.support
  total := totalMass D.literal.space D.literal.space.coords
  Z := Zmass D.literal
  atoms := D.literal.realAtoms
  muNum := D.literal.space.weight
  muDen := coordMass D.literal.space
  tNum := D.tNum
  tDen := D.tDen
  partnerMass := literalPartnerMass D.literal
  partnerJoint := literalPartnerJoint D.literal
  partnerDen := D.partnerDen
  partnerWeight := D.partnerWeight
  matchAtom := localGate D.literal
  badAtom := literalBad D.literal
  totalPos := D.literal.massPos
  emptyZ := literal_empty_Z D.literal
  supportNonempty := D.supportNE
  muDenPos := D.coordMassPos
  tDenPos := D.tDenPos
  tDenLE := D.tDenLE
  partnerDenPos := D.partnerDenPos
  atomWhole := fun p F y hy=>literal_atom_whole D.literal p F y (D.realCoords p y hy) hy
  atomUnion := fun p F y hy=>literal_atom_union D.literal p F y (D.realCoords p y hy) hy D.supportND
  outerUnion := literal_outer_union D.literal
  partnerIndep := literal_partner_independent_bound D.literal
  partnerBudget := D.partnerBudget
  saturatedBudget := D.saturation

/-- Literal saturation LLL: no abstract measure or independence premises
are left in the statement. All four finite measure identities are
derived inside weighted_literalSatModel. -/
theorem weighted_literal_saturated_lll (D : weighted_LiteralSatData) (F : List Nat)
    (hnd : F.Nodup) (hsub : ∀ e∈F,e∈D.events) :
    0<Zmass D.literal F ∧ ∀ p,
      Zmass D.literal (remove D.literal.support p F)*D.tDen p≤
        Zmass D.literal F*D.tNum p :=
  weighted_saturated_clique_ratio (weighted_literalSatModel D) F ⟨hnd,hsub⟩

theorem weighted_literal_query_cap (D : weighted_LiteralSatData) (F ps : List Nat) (q : Assignment→Nat)
    (hq : Depends q ps) (hnd : F.Nodup) (hsub : ∀ e∈F,e∈D.events) :
    (mass D.literal.space (fun x=>q x*bInd (avoidGate D.literal F x))*
      totalMass D.literal.space D.literal.space.coords)*prod D.tDen ps≤
    (mass D.literal.space q*Zmass D.literal F)*prod D.tNum ps := by
  let T:=removeMany D.literal.support ps F
  have hmono : mass D.literal.space (fun x=>q x*bInd (avoidGate D.literal F x))≤
      mass D.literal.space (fun x=>q x*bInd (avoidGate D.literal T x)) := by
    apply mass_mono
    intro x
    exact Nat.mul_le_mul_left _ (avoid_subset D.literal F T x (removeMany_sublist _ _ _).subset)
  have he := mass_disjoint_product D.literal.space ps (allSupport D.literal T) q
    (fun x=>bInd (avoidGate D.literal T x)) hq (avoid_depends D.literal T)
    (support_disjoint_removed D.literal _ _)
  have hindep : mass D.literal.space (fun x=>q x*bInd (avoidGate D.literal F x))*
      totalMass D.literal.space D.literal.space.coords≤mass D.literal.space q*Zmass D.literal T := by
    change _=mass D.literal.space q*Zmass D.literal T at he
    rw [←he]
    exact Nat.mul_le_mul_right _ hmono
  exact weighted_sat_query_bound (weighted_literalSatModel D) F ps ⟨hnd,hsub⟩
    (mass D.literal.space q) (mass D.literal.space (fun x=>q x*bInd (avoidGate D.literal F x))) hindep

#print axioms weighted_literal_saturated_lll
#print axioms weighted_literal_query_cap
end EP273.CliqueLLL

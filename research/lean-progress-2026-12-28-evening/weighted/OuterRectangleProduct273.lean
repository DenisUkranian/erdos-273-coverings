import OuterLiteralSatModel273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def singleGate (L : LiteralEvents) (e p : Nat) (x : Assignment) : Nat :=
  bInd (localGate L e p (x p))

def singleGateNum (L : LiteralEvents) (e p : Nat) : Nat :=
  nsum (fun y=>L.space.weight p y*bInd (localGate L e p y)) (L.space.atoms p)

theorem singleGate_depends (L : LiteralEvents) (e p : Nat) :
    Depends (singleGate L e p) [p] := by
  intro x y h
  unfold singleGate
  rw [h p (by simp)]

theorem singleGate_expect_ratio (L : LiteralEvents) (ps : List Nat) (e p : Nat)
    (hnd : ps.Nodup) (hp : p∈ps) (x : Assignment) :
    expect L.space ps (singleGate L e p) x*coordMass L.space p=
      totalMass L.space ps*singleGateNum L e p := by
  induction ps generalizing x with
  | nil => simp at hp
  | cons q qs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases he : q=p
    · subst q
      have hps : ∀ q∈qs,q∉[p] := by
        intro q hq hm
        have he : q=p := by simpa using hm
        subst q; exact hnd'.1 hq
      have hfn : (fun z=>L.space.weight p z*expect L.space qs (singleGate L e p) (update x p z))=
          (fun z=>(L.space.weight p z*bInd (localGate L e p z))*totalMass L.space qs) := by
        funext z
        rw [expect_outside_const L.space qs [p] _ (singleGate_depends L e p) hps]
        unfold singleGate update
        simp
        ac_rfl
      simp only [expect,totalMass,prod]
      rw [hfn,nsum_mul]
      unfold singleGateNum
      ac_rfl
    · have hp' : p∈qs := (List.mem_cons.mp hp).resolve_left (Ne.symm he)
      have hf : ∀ z,expect L.space qs (singleGate L e p) (update x q z)*coordMass L.space p=
          totalMass L.space qs*singleGateNum L e p := fun z=>ih hnd'.2 hp' (update x q z)
      simp only [expect,totalMass,prod]
      rw [←nsum_mul]
      have hfn : (fun z=>L.space.weight q z*expect L.space qs (singleGate L e p) (update x q z)*coordMass L.space p)=
          (fun z=>L.space.weight q z*(totalMass L.space qs*singleGateNum L e p)) := by
        funext z; rw [Nat.mul_assoc,hf]
      rw [hfn,nsum_mul]
      unfold coordMass
      ac_rfl

theorem singleGate_mass_ratio (L : LiteralEvents) (e p : Nat) (hp : p∈L.space.coords) :
    mass L.space (singleGate L e p)*coordMass L.space p=
      totalMass L.space L.space.coords*singleGateNum L e p :=
  singleGate_expect_ratio L L.space.coords e p L.coordsND hp zeroAssignment

theorem gateOver_depends (L : LiteralEvents) (e : Nat) (ps : List Nat) :
    Depends (fun x=>bInd (gateOver L e ps x)) ps := by
  intro x y h
  change bInd (gateOver L e ps x)=bInd (gateOver L e ps y)
  rw [gateOver_congr L e ps x y h]

theorem gateOver_cons_ind (L : LiteralEvents) (e p : Nat) (ps : List Nat) (x : Assignment) :
    bInd (gateOver L e (p::ps) x)=singleGate L e p x*bInd (gateOver L e ps x) := by
  change bInd (localGate L e p (x p) && gateOver L e ps x)=bInd (localGate L e p (x p))*bInd (gateOver L e ps x)
  generalize h1 : localGate L e p (x p)=a
  generalize h2 : gateOver L e ps x=b
  cases a <;> cases b <;> rfl

/-- Exact mass product formula for literal rectangular gate supports. -/
theorem gate_mass_product (L : LiteralEvents) (e : Nat) (ps : List Nat)
    (hnd : ps.Nodup) (hsub : ∀ p∈ps,p∈L.space.coords) :
    mass L.space (fun x=>bInd (gateOver L e ps x))*prod (coordMass L.space) ps=
      totalMass L.space L.space.coords*prod (singleGateNum L e) ps := by
  induction ps with
  | nil =>
    change mass L.space (fun _=>1)*1=totalMass L.space L.space.coords*1
    unfold mass; rw [expect_const]
    simp
  | cons p ps ih =>
    have hnd' := List.nodup_cons.mp hnd
    have h1 := mass_disjoint_product L.space [p] ps (singleGate L e p)
      (fun x=>bInd (gateOver L e ps x)) (singleGate_depends L e p) (gateOver_depends L e ps)
      (fun q hq=>by
        have he : q=p := by simpa using hq
        subst q
        exact hnd'.1)
    have he : (fun x=>bInd (gateOver L e (p::ps) x))=
      (fun x=>singleGate L e p x*bInd (gateOver L e ps x)) := funext (gateOver_cons_ind L e p ps)
    have h2 := singleGate_mass_ratio L e p (hsub p (by simp))
    have h3 := ih hnd'.2 (fun q hq=>hsub q (by simp [hq]))
    apply Nat.eq_of_mul_eq_mul_right L.massPos
    simp only [prod]
    calc
      _ = (mass L.space (fun x=>bInd (gateOver L e (p::ps) x))*totalMass L.space L.space.coords)*
          (coordMass L.space p*prod (coordMass L.space) ps) := by ac_rfl
      _ = (mass L.space (singleGate L e p)*mass L.space (fun x=>bInd (gateOver L e ps x)))*
          (coordMass L.space p*prod (coordMass L.space) ps) := by rw [he,h1]
      _ = (mass L.space (singleGate L e p)*coordMass L.space p)*
          (mass L.space (fun x=>bInd (gateOver L e ps x))*prod (coordMass L.space) ps) := by ac_rfl
      _ = _ := by rw [h2,h3]; ac_rfl

theorem prod_mul (f g : Nat→Nat) (ps : List Nat) :
    prod (fun p=>f p*g p) ps=prod f ps*prod g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [prod,ih]
    ac_rfl

theorem prod_mono (f g : Nat→Nat) (ps : List Nat) (h : ∀ p∈ps,f p≤g p) :
    prod f ps≤prod g ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq=>h q (by simp [hq])))

/-- From per-coordinate final cylinder caps and product upper weights,
derive the exact partner incidence budget used by the saturated LLL.
No independence of the conditioned survivor law is assumed: this is a
product of *baseline* marginals times the later local ratio factors. -/
theorem partnerBudget_from_rectangles (L : LiteralEvents)
    (tNum tDen capNum capDen : Nat→Nat) (weight den : Nat)
    (e p : Nat) (hnd : (L.support e).Nodup)
    (hcoordPos : ∀ r∈L.space.coords,0<coordMass L.space r)
    (htden : ∀ r,0<tDen r) (hcden : ∀ r,0<capDen r)
    (hcap : ∀ r∈(L.support e).erase p,
      singleGateNum L e r*tNum r*capDen r≤
        coordMass L.space r*tDen r*capNum r)
    (hweight : prod capNum ((L.support e).erase p)*den≤prod capDen ((L.support e).erase p)*weight) :
    literalPartnerMass L e p*prod tNum ((L.support e).erase p)*den≤
      totalMass L.space L.space.coords*prod tDen ((L.support e).erase p)*weight := by
  let S:=(L.support e).erase p
  have hsub : ∀ r∈S,r∈L.space.coords := fun r hr=>L.supportCoords e r (List.mem_of_mem_erase hr)
  have hprod := gate_mass_product L e S (hnd.erase p) hsub
  change literalPartnerMass L e p*prod (coordMass L.space) S=
    totalMass L.space L.space.coords*prod (singleGateNum L e) S at hprod
  have hc : prod (coordMass L.space) S>0 := prod_pos _ _ (fun r hr=>hcoordPos r (hsub r hr))
  have hd : prod capDen S>0 := prod_pos _ _ (fun r hr=>hcden r)
  have hcapprod := prod_mono (fun r=>singleGateNum L e r*tNum r*capDen r)
    (fun r=>coordMass L.space r*tDen r*capNum r) S hcap
  simp only [prod_mul] at hcapprod
  change literalPartnerMass L e p*prod tNum S*den≤totalMass L.space L.space.coords*prod tDen S*weight
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hc hd)
  calc
    _ = (literalPartnerMass L e p*prod (coordMass L.space) S)*prod tNum S*prod capDen S*den := by ac_rfl
    _ = totalMass L.space L.space.coords*(prod (singleGateNum L e) S*prod tNum S*prod capDen S)*den := by rw [hprod]; ac_rfl
    _ ≤ totalMass L.space L.space.coords*(prod (coordMass L.space) S*prod tDen S*prod capNum S)*den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcapprod)
    _ = (totalMass L.space L.space.coords*prod (coordMass L.space) S*prod tDen S)*(prod capNum S*den) := by ac_rfl
    _ ≤ (totalMass L.space L.space.coords*prod (coordMass L.space) S*prod tDen S)*(prod capDen S*weight) :=
      Nat.mul_le_mul_left _ hweight
    _ = _ := by ac_rfl

#print axioms gate_mass_product
#print axioms partnerBudget_from_rectangles
end EP273.CliqueLLL

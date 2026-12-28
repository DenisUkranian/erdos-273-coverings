import OuterCliqueLLL273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- One real p-coordinate atom. All denominators are explicit. The
bad-event mass is bounded both by the whole atom and by the sum of
partner rectangle masses. Taking their minimum is exact-safe. -/
theorem capped_atom_bound
    (bad muNum muDen Z W D n dNum dDen : Nat)
    (hmu : 0<muDen)
    (hcap : muNum*n*dDen≤muDen*dNum)
    (hwhole : bad*muDen≤muNum*Z)
    (hunion : D*bad*muDen≤muNum*Z*W) :
    bad*(D*n*dDen)≤Z*dNum*min D W := by
  have hwhole' := Nat.mul_le_mul_left D hwhole
  have hmin : D*bad*muDen≤muNum*Z*min D W := by
    by_cases h : D≤W
    · rw [Nat.min_eq_left h]
      simpa [Nat.mul_comm, Nat.mul_left_comm,Nat.mul_assoc] using hwhole'
    · rw [Nat.min_eq_right (by omega)]
      exact hunion
  have hh := Nat.mul_le_mul_right (n*dDen) hmin
  have hc := Nat.mul_le_mul_right (Z*min D W) hcap
  have hfin : (bad*(D*n*dDen))*muDen≤(Z*dNum*min D W)*muDen := by
    calc
      _ = (D*bad*muDen)*(n*dDen) := by ac_rfl
      _ ≤ (muNum*Z*min D W)*(n*dDen) := hh
      _ = (muNum*n*dDen)*(Z*min D W) := by ac_rfl
      _ ≤ (muDen*dNum)*(Z*min D W) := hc
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hfin hmu

/-- Integrate saturated real-atom counts and conclude one local ratio.
This is the new concentration-sensitive step; clipping is done per
actual residue atom, before summing. -/
theorem saturated_ratio_arithmetic (atoms : List Nat) (bad W : Nat→Nat)
    (Zold Znew D n dNum dDen tNum tDen : Nat)
    (hD : 0<D) (hn : 0<n) (hd : 0<dDen) (ht : 0<tDen) (hle : tDen≤tNum)
    (hAtoms : ∀ y∈atoms,bad y*(D*n*dDen)≤Zold*dNum*min D (W y))
    (hUnion : Zold≤Znew+nsum bad atoms)
    (hBudget : (nsum (fun y=>min D (W y)) atoms)*dNum*tNum≤
      D*n*dDen*(tNum-tDen)) :
    Zold*tDen≤Znew*tNum := by
  let B:=D*n*dDen
  let U:=nsum bad atoms
  let I:=nsum (fun y=>min D (W y)) atoms
  have hB : 0<B := Nat.mul_pos (Nat.mul_pos hD hn) hd
  have h1 := nsum_mono (fun y=>bad y*B) (fun y=>min D (W y)*(Zold*dNum)) atoms
    (fun y hy=>by simpa [B,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hAtoms y hy)
  rw [nsum_mul,nsum_mul] at h1
  change U*B≤I*(Zold*dNum) at h1
  have h2 := Nat.mul_le_mul_right tNum h1
  have h3 := Nat.mul_le_mul_right Zold hBudget
  have h4 : (U*tNum)*B≤((tNum-tDen)*Zold)*B := by
    calc
      _ = (U*B)*tNum := by ac_rfl
      _ ≤ (I*(Zold*dNum))*tNum := h2
      _ = (I*dNum*tNum)*Zold := by ac_rfl
      _ ≤ (B*(tNum-tDen))*Zold := h3
      _ = _ := by ac_rfl
  have hU := Nat.le_of_mul_le_mul_right h4 hB
  have hh := Nat.mul_le_mul_right tNum hUnion
  change Zold*tNum≤(Znew+U)*tNum at hh
  rw [Nat.add_mul] at hh
  have hdec : tNum-tDen+tDen=tNum := Nat.sub_add_cancel hle
  have heq : Zold*tNum=(tNum-tDen)*Zold+Zold*tDen := by
    calc
      _ = Zold*((tNum-tDen)+tDen) := by rw [hdec]
      _ = _ := by rw [Nat.mul_add,Nat.mul_comm Zold (tNum-tDen)]
  rw [heq] at hh
  omega

/-- A finite saturated model separates primitive finite-measure
identities from the clique induction. partnerJoint is the mass of a
partner rectangle together with avoidance of T. badAtom is the mass of
the union of currently forbidden events at a real value of p. -/
structure SatModel where
  events : List Nat
  support : Nat→List Nat
  total : Nat
  Z : List Nat→Nat
  atoms : Nat→List Nat
  atomN : Nat→Nat
  muNum : Nat→Nat→Nat
  muDen : Nat→Nat
  dNum : Nat→Nat
  dDen : Nat→Nat
  tNum : Nat→Nat
  tDen : Nat→Nat
  partnerMass : Nat→Nat→Nat
  partnerJoint : Nat→Nat→List Nat→Nat
  partnerDen : Nat→Nat
  partnerWeight : Nat→Nat→Nat
  matchAtom : Nat→Nat→Nat→Bool
  badAtom : Nat→List Nat→Nat→Nat
  totalPos : 0<total
  emptyZ : Z []=total
  supportNonempty : ∀ e∈events,support e≠[]
  atomNPos : ∀ p,0<atomN p
  muDenPos : ∀ p,0<muDen p
  dDenPos : ∀ p,0<dDen p
  tDenPos : ∀ p,0<tDen p
  tDenLE : ∀ p,tDen p≤tNum p
  partnerDenPos : ∀ p,0<partnerDen p
  uniformDensity : ∀ p y,y∈atoms p→muNum p y*atomN p*dDen p≤muDen p*dNum p
  atomWhole : ∀ p F y,y∈atoms p→
    badAtom p F y*muDen p≤muNum p y*Z (remove support p F)
  atomUnion : ∀ p F y,y∈atoms p→
    badAtom p F y*muDen p≤muNum p y*
      nsum (fun e=>if matchAtom e p y then partnerJoint e p (remove support p F) else 0) (clique support p F)
  outerUnion : ∀ p F,Z (remove support p F)≤Z F+nsum (badAtom p F) (atoms p)
  partnerIndep : ∀ e p T,partnerJoint e p T*total≤
    partnerMass e p*Z (removeMany support ((support e).erase p) T)
  partnerBudget : ∀ e∈events,∀ p∈support e,
    partnerMass e p*prod tNum ((support e).erase p)*partnerDen p≤
      total*prod tDen ((support e).erase p)*partnerWeight e p
  saturatedBudget : ∀ F,F.Nodup→(∀ e∈F,e∈events)→∀ p,
    (nsum (fun y=>min (partnerDen p)
      (nsum (fun e=>if matchAtom e p y then partnerWeight e p else 0) (clique support p F))) (atoms p))*
      dNum p*tNum p≤partnerDen p*atomN p*dDen p*(tNum p-tDen p)

/-- General ratio property independent of which arithmetic bound is
used to control each clique. -/
def satGood (M : SatModel) (F : List Nat) : Prop := F.Nodup ∧ ∀ e∈F,e∈M.events
def satRatio (M : SatModel) (F : List Nat) : Prop :=
  0<M.Z F ∧ ∀ p,M.Z (remove M.support p F)*M.tDen p≤M.Z F*M.tNum p

theorem satGood_sublist (M : SatModel) (F T : List Nat) (h : satGood M F)
    (hsub : List.Sublist T F) : satGood M T :=
  ⟨hsub.nodup h.1,fun e he=>h.2 e (hsub.subset he)⟩

theorem sat_ratios_many (M : SatModel) (F ps : List Nat)
    (hr : ∀ T,List.Sublist T F→satRatio M T) :
    M.Z (removeMany M.support ps F)*prod M.tDen ps≤M.Z F*prod M.tNum ps := by
  induction ps generalizing F with
  | nil => simp [removeMany,prod]
  | cons p ps ih =>
    let T:=remove M.support p F
    have hT := remove_sublist M.support p F
    have h1 := (hr F (List.Sublist.refl _)).2 p
    have h2 := ih T (fun U hU=>hr U (hU.trans hT))
    change M.Z (removeMany M.support ps T)*(M.tDen p*prod M.tDen ps)≤
      M.Z F*(M.tNum p*prod M.tNum ps)
    calc
      _ = (M.Z (removeMany M.support ps T)*prod M.tDen ps)*M.tDen p := by ac_rfl
      _ ≤ (M.Z T*prod M.tNum ps)*M.tDen p := Nat.mul_le_mul_right _ h2
      _ = (M.Z T*M.tDen p)*prod M.tNum ps := by ac_rfl
      _ ≤ (M.Z F*M.tNum p)*prod M.tNum ps := Nat.mul_le_mul_right _ h1
      _ = _ := by ac_rfl

theorem partner_bound (M : SatModel) (F T : List Nat) (e p : Nat)
    (hF : satGood M F) (he : e∈clique M.support p F)
    (hr : ∀ U,List.Sublist U T→satRatio M U) :
    M.partnerJoint e p T*M.partnerDen p≤M.partnerWeight e p*M.Z T := by
  obtain ⟨heF,hp⟩ := (clique_mem M.support p F e).mp he
  let ps := (M.support e).erase p
  let A := prod M.tNum ps
  let B := prod M.tDen ps
  let U := removeMany M.support ps T
  have hB : 0<B := prod_pos M.tDen ps (fun r hr=>M.tDenPos r)
  have hb : 0<M.total*B := Nat.mul_pos M.totalPos hB
  have hr1 := sat_ratios_many M T ps hr
  have hi := M.partnerIndep e p T
  have hinc := M.partnerBudget e (hF.2 e heF) p hp
  have hfinal : (M.partnerJoint e p T*M.partnerDen p)*(M.total*B)≤
      (M.partnerWeight e p*M.Z T)*(M.total*B) := by
    calc
      _ = (M.partnerJoint e p T*M.total)*B*M.partnerDen p := by ac_rfl
      _ ≤ (M.partnerMass e p*M.Z U)*B*M.partnerDen p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
      _ = (M.Z U*B)*(M.partnerMass e p*M.partnerDen p) := by ac_rfl
      _ ≤ (M.Z T*A)*(M.partnerMass e p*M.partnerDen p) := Nat.mul_le_mul_right _ hr1
      _ = (M.partnerMass e p*A*M.partnerDen p)*M.Z T := by ac_rfl
      _ ≤ (M.total*B*M.partnerWeight e p)*M.Z T := Nat.mul_le_mul_right _ hinc
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hfinal hb

theorem saturated_step (M : SatModel) (F : List Nat) (p : Nat)
    (hF : satGood M F)
    (hr : ∀ U,List.Sublist U (remove M.support p F)→satRatio M U) :
    M.Z (remove M.support p F)*M.tDen p≤M.Z F*M.tNum p := by
  let T:=remove M.support p F
  let W := fun y=>nsum (fun e=>if M.matchAtom e p y then M.partnerWeight e p else 0) (clique M.support p F)
  have hAtoms : ∀ y∈M.atoms p,M.badAtom p F y*(M.partnerDen p*M.atomN p*M.dDen p)≤
      M.Z T*M.dNum p*min (M.partnerDen p) (W y) := by
    intro y hy
    have h1 := M.atomUnion p F y hy
    have h2 := Nat.mul_le_mul_left (M.partnerDen p) h1
    let V:=nsum (fun e=>if M.matchAtom e p y then M.partnerJoint e p T else 0) (clique M.support p F)
    have h3 : V*M.partnerDen p≤W y*M.Z T := by
      unfold V W
      rw [←nsum_mul,←nsum_mul]
      apply nsum_mono
      intro e he
      change (if M.matchAtom e p y then M.partnerJoint e p T else 0)*M.partnerDen p≤
        (if M.matchAtom e p y then M.partnerWeight e p else 0)*M.Z T
      cases hme : M.matchAtom e p y
      · simp
      · simpa [hme] using partner_bound M F T e p hF he hr
    have hu : M.partnerDen p*M.badAtom p F y*M.muDen p≤M.muNum p y*M.Z T*W y := by
      calc
        _ = M.partnerDen p*(M.badAtom p F y*M.muDen p) := by ac_rfl
        _ ≤ M.partnerDen p*(M.muNum p y*V) := h2
        _ = M.muNum p y*(V*M.partnerDen p) := by ac_rfl
        _ ≤ M.muNum p y*(W y*M.Z T) := Nat.mul_le_mul_left _ h3
        _ = _ := by ac_rfl
    exact capped_atom_bound _ _ _ _ _ _ _ _ _ (M.muDenPos p)
      (M.uniformDensity p y hy) (M.atomWhole p F y hy) hu
  exact saturated_ratio_arithmetic (M.atoms p) (M.badAtom p F) W
    (M.Z T) (M.Z F) (M.partnerDen p) (M.atomN p) (M.dNum p) (M.dDen p) (M.tNum p) (M.tDen p)
    (M.partnerDenPos p) (M.atomNPos p) (M.dDenPos p) (M.tDenPos p) (M.tDenLE p)
    hAtoms (M.outerUnion p F) (M.saturatedBudget F hF.1 hF.2 p)

theorem saturated_clique_ratio (M : SatModel) (F : List Nat) (hF : satGood M F) :
    satRatio M F := by
  classical
  have H : ∀ n,∀ F : List Nat,F.length=n→satGood M F→satRatio M F := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hlen hF
      have step : ∀ p,(∃ e∈F,p∈M.support e)→
          0<M.Z F ∧ M.Z (remove M.support p F)*M.tDen p≤M.Z F*M.tNum p := by
        intro p hp
        obtain ⟨e,he,hpe⟩ := hp
        let T:=remove M.support p F
        have hTsub := remove_sublist M.support p F
        have hTlt : T.length<n := by rw [←hlen]; exact remove_strict M.support p e F he hpe
        have hr : ∀ U,List.Sublist U T→satRatio M U := by
          intro U hU
          exact ih U.length (Nat.lt_of_le_of_lt hU.length_le hTlt) U rfl
            (satGood_sublist M F U hF (hU.trans hTsub))
        have hratio := saturated_step M F p hF hr
        change M.Z T*M.tDen p≤M.Z F*M.tNum p at hratio
        have hz : 0<M.Z T*M.tDen p := Nat.mul_pos (hr T (List.Sublist.refl _)).1 (M.tDenPos p)
        refine ⟨?_,hratio⟩
        by_cases he : M.Z F=0
        · rw [he,Nat.zero_mul] at hratio
          exact False.elim (by omega)
        · omega
      by_cases hsome : ∃ p,∃ e∈F,p∈M.support e
      · obtain ⟨p,hp⟩ := hsome
        refine ⟨(step p hp).1,?_⟩
        intro q
        by_cases hq : ∃ e∈F,q∈M.support e
        · exact (step q hq).2
        · have hnone : ∀ e∈F,q∉M.support e := by
            intro e he hqe; exact hq ⟨e,he,hqe⟩
          rw [remove_eq_if_empty _ _ _ hnone]
          exact Nat.mul_le_mul_left _ (M.tDenLE q)
      · by_cases hnil : F=[]
        · subst F
          refine ⟨by rw [M.emptyZ]; exact M.totalPos,?_⟩
          intro p
          exact Nat.mul_le_mul_left _ (M.tDenLE p)
        · obtain ⟨e,he⟩ : ∃ e,e∈F := by
            cases F with
            | nil => exact False.elim (hnil rfl)
            | cons e F => exact ⟨e,by simp⟩
          have hne := M.supportNonempty e (hF.2 e he)
          obtain ⟨p,hp⟩ : ∃ p,p∈M.support e := by
            cases hs : M.support e with
            | nil => exact False.elim (hne hs)
            | cons p ps => exact ⟨p,by simp [hs]⟩
          exact False.elim (hsome ⟨p,e,he,hp⟩)
  exact H F.length F rfl hF

#print axioms saturated_ratio_arithmetic
#print axioms saturated_clique_ratio
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false

/-- Conditional rectangle bound under the saturated LLL. A query depends
only on ps; its joint mass with avoidance is bounded by its original
mass times the avoidance mass after removing incident events. This
primitive independence identity gives the full product ratio after
conditioning. -/
theorem sat_query_bound (M : SatModel) (F ps : List Nat) (hF : satGood M F)
    (queryMass jointMass : Nat)
    (hindep : jointMass*M.total≤queryMass*M.Z (removeMany M.support ps F)) :
    (jointMass*M.total)*prod M.tDen ps≤
      (queryMass*M.Z F)*prod M.tNum ps := by
  have hr : ∀ T,List.Sublist T F→satRatio M T :=
    fun T hT=>saturated_clique_ratio M T (satGood_sublist M F T hF hT)
  have hh := sat_ratios_many M F ps hr
  calc
    _ ≤ (queryMass*M.Z (removeMany M.support ps F))*prod M.tDen ps :=
      Nat.mul_le_mul_right _ hindep
    _ = queryMass*(M.Z (removeMany M.support ps F)*prod M.tDen ps) := by ac_rfl
    _ ≤ queryMass*(M.Z F*prod M.tNum ps) := Nat.mul_le_mul_left _ hh
    _ = _ := by ac_rfl

theorem dummy_union_survival (D Z good : Nat) (ps : List Nat)
    (dummy loss : Nat→Nat)
    (hUnion : Z≤good+nsum dummy ps)
    (hDummy : ∀ p∈ps,dummy p*D≤Z*loss p) :
    Z*(D-nsum loss ps)≤good*D := by
  have hh := nsum_mono (fun p=>dummy p*D) (fun p=>loss p*Z) ps
    (fun p hp=>by simpa [Nat.mul_comm] using hDummy p hp)
  rw [nsum_mul,nsum_mul] at hh
  have hU := Nat.mul_le_mul_right D hUnion
  rw [Nat.add_mul] at hU
  by_cases h : nsum loss ps≤D
  · have he : Z*D=Z*(D-nsum loss ps)+nsum loss ps*Z := by
      calc
        _ = Z*((D-nsum loss ps)+nsum loss ps) := by rw [Nat.sub_add_cancel h]
        _ = _ := by rw [Nat.mul_add,Nat.mul_comm Z (nsum loss ps)]
    rw [he] at hU
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
    exact Nat.zero_le _

#print axioms sat_query_bound
#print axioms dummy_union_survival
end EP273.CliqueLLL

import Std
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def incident (support : Nat→List Nat) (p e : Nat) : Bool := (support e).contains p
def remove (support : Nat→List Nat) (p : Nat) (F : List Nat) : List Nat :=
  F.filter (fun e=> !incident support p e)
def clique (support : Nat→List Nat) (p : Nat) (F : List Nat) : List Nat :=
  F.filter (incident support p)
def removeMany (support : Nat→List Nat) (ps : List Nat) (F : List Nat) : List Nat :=
  ps.foldl (fun F p=>remove support p F) F

def prod (f : Nat→Nat) : List Nat→Nat
  | [] => 1
  | x::xs => f x*prod f xs
def nsum (f : Nat→Nat) (xs : List Nat) : Nat := (xs.map f).sum

theorem remove_mem (support : Nat→List Nat) (p : Nat) (F : List Nat) (e : Nat) :
    e∈remove support p F ↔ e∈F ∧ p∉support e := by
  simp [remove,incident,List.mem_filter,List.contains_iff_mem]

theorem clique_mem (support : Nat→List Nat) (p : Nat) (F : List Nat) (e : Nat) :
    e∈clique support p F ↔ e∈F ∧ p∈support e := by
  simp [clique,incident,List.mem_filter,List.contains_iff_mem]

theorem remove_sublist (support : Nat→List Nat) (p : Nat) (F : List Nat) :
    List.Sublist (remove support p F) F := List.filter_sublist

theorem removeMany_sublist (support : Nat→List Nat) (ps F : List Nat) :
    List.Sublist (removeMany support ps F) F := by
  induction ps generalizing F with
  | nil => exact List.Sublist.refl _
  | cons p ps ih =>
    exact (ih (remove support p F)).trans (remove_sublist _ _ _)

theorem removeMany_mem (support : Nat→List Nat) (ps F : List Nat) (e : Nat) :
    e∈removeMany support ps F ↔ e∈F ∧ ∀ p∈ps,p∉support e := by
  induction ps generalizing F with
  | nil => simp [removeMany]
  | cons p ps ih =>
    change e∈removeMany support ps (remove support p F) ↔ _
    rw [ih,remove_mem]
    constructor
    · intro h
      refine ⟨h.1.1,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h.1.2
      · exact h.2 q hq
    · intro h
      exact ⟨⟨h.1,h.2 p (by simp)⟩,fun q hq=>h.2 q (by simp [hq])⟩

theorem removeMany_absent (support : Nat→List Nat) (ps F : List Nat) (p : Nat)
    (hp : ∀ e∈F,p∉support e) :
    removeMany support (ps.erase p) F=removeMany support ps F := by
  have hfilter : ∀ qs, removeMany support qs F=F.filter (fun e=>qs.all (fun q=> !(support e).contains q)) := by
    intro qs
    induction qs generalizing F with
    | nil =>
      change F=F.filter (fun _=>true)
      exact (List.filter_eq_self.mpr (fun _ _=>rfl)).symm
    | cons q qs ih =>
      change removeMany support qs (remove support q F)=_
      rw [ih _ (fun e he=>hp e ((remove_mem support q F e).mp he).1)]
      unfold remove
      rw [List.filter_filter]
      apply List.filter_congr
      intro e he
      simp [incident,Bool.and_comm]
  rw [hfilter,hfilter]
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · intro h q hq
    by_cases heq : q=p
    · subst q; simpa [List.contains_iff_mem] using hp e he
    · exact h q ((List.mem_erase_of_ne heq).mpr hq)
  · intro h q hq
    exact h q (List.mem_of_mem_erase hq)

theorem prod_pos (f : Nat→Nat) (xs : List Nat) (h : ∀ x∈xs,0<f x) : 0<prod f xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih =>
    exact Nat.mul_pos (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem nsum_mono (f g : Nat→Nat) (xs : List Nat) (h : ∀ x∈xs,f x≤g x) :
    nsum f xs≤nsum g xs := by
  induction xs with
  | nil => simp [nsum]
  | cons a xs ih =>
    simp only [nsum,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem nsum_mul (f : Nat→Nat) (xs : List Nat) (k : Nat) :
    nsum (fun x=>f x*k) xs=nsum f xs*k := by
  induction xs with
  | nil => simp [nsum]
  | cons a xs ih =>
    simp only [nsum,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.add_mul]

/-- A finite scaled avoidance-mass model. All probabilities have common
denominator total. The two measure premises are a literal union bound
and independence (or lopsided domination) after removing all events
sharing a coordinate; these are proved separately by finite product
counting for the intended source. -/
structure Model where
  events : List Nat
  support : Nat→List Nat
  total : Nat
  Z : List Nat→Nat
  eventMass : Nat→Nat
  jointAvoid : Nat→List Nat→Nat
  num : Nat→Nat
  den : Nat→Nat
  w : Nat→Nat→Nat
  supportNonempty : ∀ e∈events,support e≠[]
  totalPos : 0<total
  emptyZ : Z []=total
  denomPos : ∀ p,0<den p
  denomLE : ∀ p,den p≤num p
  unionBound : ∀ F p,Z (remove support p F)≤Z F+
    nsum (fun e=>jointAvoid e (remove support p F)) (clique support p F)
  independentBound : ∀ e F, jointAvoid e F*total≤
    eventMass e*Z (removeMany support (support e) F)
  incidenceBound : ∀ e∈events,∀ p∈support e,
    eventMass e*prod num ((support e).erase p)*num p≤
      total*prod den ((support e).erase p)*w e p
  budget : ∀ F,F.Nodup→(∀ e∈F,e∈events)→∀ p,
    nsum (fun e=>w e p) (clique support p F)≤num p-den p

def goodSet (M : Model) (F : List Nat) : Prop := F.Nodup ∧ ∀ e∈F,e∈M.events

def ratioOK (M : Model) (F : List Nat) : Prop :=
  0<M.Z F ∧ ∀ p,M.Z (remove M.support p F)*M.den p≤M.Z F*M.num p

theorem goodSet_sublist (M : Model) (F T : List Nat) (h : goodSet M F)
    (hsub : List.Sublist T F) : goodSet M T :=
  ⟨hsub.nodup h.1,fun e he=>h.2 e (hsub.subset he)⟩

theorem ratios_many (M : Model) (F ps : List Nat)
    (hr : ∀ T,List.Sublist T F→ratioOK M T) :
    M.Z (removeMany M.support ps F)*prod M.den ps≤M.Z F*prod M.num ps := by
  induction ps generalizing F with
  | nil => simp [removeMany,prod]
  | cons p ps ih =>
    let T:=remove M.support p F
    have hT := remove_sublist M.support p F
    have h1 := (hr F (List.Sublist.refl _)).2 p
    have h2 := ih T (fun U hU=>hr U (hU.trans hT))
    change M.Z (removeMany M.support ps T)*(M.den p*prod M.den ps)≤
      M.Z F*(M.num p*prod M.num ps)
    calc
      _ = (M.Z (removeMany M.support ps T)*prod M.den ps)*M.den p := by ac_rfl
      _ ≤ (M.Z T*prod M.num ps)*M.den p := Nat.mul_le_mul_right _ h2
      _ = (M.Z T*M.den p)*prod M.num ps := by ac_rfl
      _ ≤ (M.Z F*M.num p)*prod M.num ps := Nat.mul_le_mul_right _ h1
      _ = _ := by ac_rfl

theorem remove_strict (support : Nat→List Nat) (p e : Nat) (F : List Nat)
    (he : e∈F) (hp : p∈support e) :
    (remove support p F).length<F.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨e,he,by simp [incident,List.contains_iff_mem,hp]⟩

theorem remove_eq_if_empty (support : Nat→List Nat) (p : Nat) (F : List Nat)
    (h : ∀ e∈F,p∉support e) : remove support p F=F := by
  apply List.filter_eq_self.mpr
  intro e he
  simp [incident,List.contains_iff_mem,h e he]

/-- Linear clique local lemma: positivity and the simultaneous ratio
for deleting every event incident with one coordinate. -/
theorem clique_ratio (M : Model) (F : List Nat) (hF : goodSet M F) : ratioOK M F := by
  classical
  have H : ∀ n,∀ F : List Nat,F.length=n→goodSet M F→ratioOK M F := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hlen hF
      -- First prove each nonempty clique inequality and positivity of Z(F)
      -- together, using only proper sublists.
      have step : ∀ p,(∃ e∈F,p∈M.support e)→
          0<M.Z F ∧ M.Z (remove M.support p F)*M.den p≤M.Z F*M.num p := by
        intro p hp
        obtain ⟨e,he,hpe⟩ := hp
        let T:=remove M.support p F
        have hTsub := remove_sublist M.support p F
        have hTlt : T.length<n := by rw [←hlen]; exact remove_strict M.support p e F he hpe
        have hTgood := goodSet_sublist M F T hF hTsub
        have hTr := ih T.length hTlt T rfl hTgood
        have hTnone : ∀ e∈T,p∉M.support e := fun e he=>(remove_mem M.support p F e).mp he|>.2
        have hrat : ∀ U,List.Sublist U T→ratioOK M U := by
          intro U hU
          have hlt : U.length<n := Nat.lt_of_le_of_lt hU.length_le hTlt
          exact ih U.length hlt U rfl (goodSet_sublist M T U hTgood hU)
        have hterm : ∀ f∈clique M.support p F,
            M.jointAvoid f T*M.num p≤M.w f p*M.Z T := by
          intro f hf
          obtain ⟨hfF,hpf⟩ := (clique_mem M.support p F f).mp hf
          let ps := (M.support f).erase p
          let A := prod M.num ps
          let B := prod M.den ps
          let U := removeMany M.support ps T
          have hB : 0<B := prod_pos M.den ps (fun r hr=>M.denomPos r)
          have hb : 0<M.total*B := Nat.mul_pos M.totalPos hB
          have hr := ratios_many M T ps hrat
          have hi := M.independentBound f T
          rw [←removeMany_absent M.support (M.support f) T p hTnone] at hi
          have hinc := M.incidenceBound f (hF.2 f hfF) p hpf
          have hfinal : (M.jointAvoid f T*M.num p)*(M.total*B)≤(M.w f p*M.Z T)*(M.total*B) := by
            calc
              _ = (M.jointAvoid f T*M.total)*B*M.num p := by ac_rfl
              _ ≤ (M.eventMass f*M.Z U)*B*M.num p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
              _ = (M.Z U*B)*(M.eventMass f*M.num p) := by ac_rfl
              _ ≤ (M.Z T*A)*(M.eventMass f*M.num p) := Nat.mul_le_mul_right _ hr
              _ = (M.eventMass f*A*M.num p)*M.Z T := by ac_rfl
              _ ≤ (M.total*B*M.w f p)*M.Z T := Nat.mul_le_mul_right _ hinc
              _ = _ := by ac_rfl
          exact Nat.le_of_mul_le_mul_right hfinal hb
        have hsum := nsum_mono (fun f=>M.jointAvoid f T*M.num p) (fun f=>M.w f p*M.Z T)
          (clique M.support p F) hterm
        rw [nsum_mul,nsum_mul] at hsum
        have hbud := M.budget F hF.1 hF.2 p
        have hsum2 := Nat.le_trans hsum (Nat.mul_le_mul_right (M.Z T) hbud)
        have hu := M.unionBound F p
        have hu2 := Nat.mul_le_mul_right (M.num p) hu
        have hdle := M.denomLE p
        have hdecomp : (M.num p-M.den p)+M.den p=M.num p := Nat.sub_add_cancel hdle
        have heq : M.Z T*M.num p=(M.num p-M.den p)*M.Z T+M.Z T*M.den p := by
          calc
            _ = M.Z T*((M.num p-M.den p)+M.den p) := by rw [hdecomp]
            _ = _ := by rw [Nat.mul_add,Nat.mul_comm (M.Z T) (M.num p-M.den p)]
        have hratio : M.Z T*M.den p≤M.Z F*M.num p := by
          change M.Z T*M.num p≤(M.Z F+nsum (fun e=>M.jointAvoid e T) (clique M.support p F))*M.num p at hu2
          rw [Nat.add_mul,heq] at hu2
          omega
        have hz : 0<M.Z T*M.den p := Nat.mul_pos hTr.1 (M.denomPos p)
        refine ⟨?_,hratio⟩
        by_cases he : M.Z F=0
        · rw [he,Nat.zero_mul] at hratio
          omega
        · omega
      by_cases hsome : ∃ p,∃ e∈F,p∈M.support e
      · obtain ⟨p,hp⟩ := hsome
        have hz := (step p hp).1
        refine ⟨hz,?_⟩
        intro q
        by_cases hq : ∃ e∈F,q∈M.support e
        · exact (step q hq).2
        · have hnone : ∀ e∈F,q∉M.support e := by
            intro e he hqe; exact hq ⟨e,he,hqe⟩
          rw [remove_eq_if_empty _ _ _ hnone]
          exact Nat.mul_le_mul_left _ (M.denomLE q)
      · -- No event has any support. In the intended source all mixed
        -- events have nonempty support, so this can only be the empty list.
        -- Require this explicitly in the stronger source wrapper below.
        by_cases hnil : F=[]
        · subst F
          refine ⟨by rw [M.emptyZ]; exact M.totalPos,?_⟩
          intro p
          exact Nat.mul_le_mul_left _ (M.denomLE p)
        · obtain ⟨e,he⟩ : ∃ e,e∈F := by cases F with
            | nil => exact False.elim (hnil rfl)
            | cons e F => exact ⟨e,by simp⟩
          have hne := M.supportNonempty e (hF.2 e he)
          obtain ⟨p,hp⟩ : ∃ p,p∈M.support e := by
            cases hs : M.support e with
            | nil => exact False.elim (hne hs)
            | cons p ps => exact ⟨p,by simp [hs]⟩
          exact False.elim (hsome ⟨p,e,he,hp⟩)
  exact H F.length F rfl hF


#print axioms clique_ratio
end EP273.CliqueLLL

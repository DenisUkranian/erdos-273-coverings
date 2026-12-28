import OuterCliqueLLL273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Conflict list, retaining the original order of the conditioning set. -/
def conflicts (c : Nat→Nat→Bool) (e : Nat) (F : List Nat) : List Nat := F.filter (c e)
def nonconflicts (c : Nat→Nat→Bool) (e : Nat) (F : List Nat) : List Nat := F.filter (fun f=> !c e f)

structure LopsidedModel where
  events : List Nat
  conflict : Nat→Nat→Bool
  total : Nat
  Z : List Nat→Nat
  mass : Nat→Nat
  joint : Nat→List Nat→Nat
  num : Nat→Nat
  den : Nat→Nat
  totalPos : 0<total
  emptyZ : Z []=total
  denPos : ∀ e,0<den e
  numLT : ∀ e,num e<den e
  Z_perm : ∀ F T : List Nat,F.Perm T→Z F=Z T
  split : ∀ e F,Z (e::F)+joint e F=Z F
  joint_mono : ∀ e F T,(∀ t∈T,t∈F)→joint e F≤joint e T
  lop : ∀ e T,(∀ t∈T,conflict e t=false)→joint e T*total≤mass e*Z T
  budget : ∀ e∈events,∀ F : List Nat,F.Nodup→(∀ f∈F,f∈events)→e∉F→
    mass e*den e*prod den (conflicts conflict e F)≤
      total*num e*prod (fun f=>den f-num f) (conflicts conflict e F)

def LopGood (M : LopsidedModel) (F : List Nat) : Prop := F.Nodup ∧ ∀ e∈F,e∈M.events

def LopOK (M : LopsidedModel) (F : List Nat) : Prop :=
  0<M.Z F ∧ ∀ e∈M.events,e∉F→M.joint e F*M.den e≤M.Z F*M.num e

theorem lopGood_sublist (M : LopsidedModel) (F T : List Nat) (h : LopGood M F) (hsub : T.Sublist F) : LopGood M T :=
  ⟨hsub.nodup h.1,fun e he=>h.2 e (hsub.subset he)⟩

/-- Convert one conditional upper bound into an exact avoidance ratio. -/
theorem lop_ratio_one (M : LopsidedModel) (e : Nat) (F : List Nat)
    (h : M.joint e F*M.den e≤M.Z F*M.num e) :
    M.Z F*(M.den e-M.num e)≤M.Z (e::F)*M.den e := by
  have hs:=congrArg (fun z=>z*M.den e) (M.split e F)
  change (M.Z (e::F)+M.joint e F)*M.den e=M.Z F*M.den e at hs
  rw [Nat.add_mul] at hs
  rw [Nat.mul_sub]
  omega

/-- Chain a list of incident events onto a fixed nonincident conditioning
set. All intermediate conditional inequalities have smaller cardinality. -/
theorem lop_ratio_chain (M : LopsidedModel) (N T : List Nat) (n : Nat)
    (hgood : LopGood M (N++T)) (hlen : (N++T).length≤n)
    (hr : ∀ F : List Nat,F.length<n→LopGood M F→LopOK M F) :
    M.Z T*prod (fun e=>M.den e-M.num e) N≤M.Z (N++T)*prod M.den N := by
  induction N with
  | nil=>simp [prod]
  | cons e N ih=>
    have hnd:=List.nodup_cons.mp hgood.1
    have hsub : LopGood M (N++T) := ⟨hnd.2,fun f hf=>hgood.2 f (by simp [hf])⟩
    have hlt:(N++T).length<n := by simp only [List.length_cons,List.length_append] at hlen ⊢; omega
    have h1:=ih hsub (Nat.le_of_lt hlt)
    have h2:=lop_ratio_one M e (N++T) ((hr _ hlt hsub).2 e (hgood.2 e (by simp)) hnd.1)
    change M.Z T*((M.den e-M.num e)*prod (fun f=>M.den f-M.num f) N)≤M.Z (e::(N++T))*(M.den e*prod M.den N)
    calc
      _=(M.Z T*prod (fun f=>M.den f-M.num f) N)*(M.den e-M.num e) := by ac_rfl
      _≤(M.Z (N++T)*prod M.den N)*(M.den e-M.num e) := Nat.mul_le_mul_right _ h1
      _=(M.Z (N++T)*(M.den e-M.num e))*prod M.den N := by ac_rfl
      _≤(M.Z (e::(N++T))*M.den e)*prod M.den N := Nat.mul_le_mul_right _ h2
      _=_ := by ac_rfl

/-- Stable partition into conflicts and nonconflicts is a permutation. -/
theorem conflicts_partition_perm (c : Nat→Nat→Bool) (e : Nat) (F : List Nat) :
    (conflicts c e F++nonconflicts c e F).Perm F := by
  induction F with
  | nil=>exact List.Perm.nil
  | cons f fs ih=>
    by_cases h:c e f=true
    · simpa [conflicts,nonconflicts,h] using ih.cons f
    · have h0:c e f=false := by cases h':c e f <;> simp_all
      simp only [conflicts,nonconflicts,List.filter_cons,h0,Bool.false_eq_true,if_false,Bool.not_false,if_true]
      apply List.Perm.trans _ (ih.cons f)
      exact List.perm_middle

/-- Standard lopsided LLL induction in denominator-cleared form. The
only lopsided premise is the nonconflict joint domination; no event
independence is assumed. -/
theorem lopsided_lll (M : LopsidedModel) (F : List Nat) (hF : LopGood M F) : LopOK M F := by
  have H : ∀ n,∀ F : List Nat,F.length=n→LopGood M F→LopOK M F := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro F hlen hF
      have hr : ∀ T : List Nat,T.length<n→LopGood M T→LopOK M T := fun T ht hT=>ih T.length ht T rfl hT
      have hpos : 0<M.Z F := by
        cases F with
        | nil=>rw [M.emptyZ]; exact M.totalPos
        | cons e F=>
          have hnd:=List.nodup_cons.mp hF.1
          have hsub : LopGood M F := ⟨hnd.2,fun f hf=>hF.2 f (by simp [hf])⟩
          have hlt:F.length<n := by simp at hlen; omega
          have hh:=hr F hlt hsub
          have hratio:=lop_ratio_one M e F (hh.2 e (hF.2 e (by simp)) hnd.1)
          have hpositive:=Nat.mul_pos hh.1 (show 0<M.den e-M.num e from by have:=M.numLT e; omega)
          by_cases he:M.Z (e::F)=0
          · rw [he,Nat.zero_mul] at hratio; omega
          · omega
      refine ⟨hpos,?_⟩
      intro e he heF
      let N:=conflicts M.conflict e F
      let T:=nonconflicts M.conflict e F
      have hperm:(N++T).Perm F := conflicts_partition_perm _ _ _
      have hg:LopGood M (N++T) := ⟨hperm.nodup_iff.mpr hF.1,fun f hf=>hF.2 f (hperm.mem_iff.mp hf)⟩
      have hl:(N++T).length≤n := by rw [hperm.length_eq,hlen]; exact Nat.le_refl _
      have hratio:=lop_ratio_chain M N T n hg hl hr
      rw [M.Z_perm _ _ hperm] at hratio
      have hmono:= M.joint_mono e F T (fun f hf=>(List.mem_filter.mp hf).1)
      have hlop:=M.lop e T (fun f hf=>by
        have h: (!M.conflict e f)=true := (List.mem_filter.mp hf).2
        cases hc:M.conflict e f <;> simp_all)
      have hb:=M.budget e he F hF.1 hF.2 heF
      change M.mass e*M.den e*prod M.den N≤M.total*M.num e*prod (fun f=>M.den f-M.num f) N at hb
      let C:=prod (fun f=>M.den f-M.num f) N
      let D:=prod M.den N
      have hc : 0<C := prod_pos _ _ (fun f _=>by have:=M.numLT f; omega)
      have hd : 0<D := prod_pos _ _ (fun f _=>M.denPos f)
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos M.totalPos (Nat.mul_pos hc hd))
      calc
        _=((M.joint e F*M.total)*M.den e)*C*D := by ac_rfl
        _≤((M.joint e T*M.total)*M.den e)*C*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono)))
        _≤((M.mass e*M.Z T)*M.den e)*C*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlop))
        _=(M.mass e*M.den e*D)*(M.Z T*C) := by ac_rfl
        _≤(M.mass e*M.den e*D)*(M.Z F*D) := Nat.mul_le_mul_left _ hratio
        _≤(M.total*M.num e*C)*(M.Z F*D) := Nat.mul_le_mul_right _ hb
        _=_ := by ac_rfl
  exact H F.length F rfl hF

/-- Any query, not necessarily an event, obeys the exact conflict-local
conditional cap when its nonconflict domination is available. -/
theorem lopsided_query (M : LopsidedModel) (F : List Nat) (hF : LopGood M F)
    (c : Nat→Bool) (m : Nat) (J : List Nat→Nat)
    (hmono : ∀ F T,(∀ f∈T,f∈F)→J F≤J T)
    (hlop : ∀ T,(∀ f∈T,c f=false)→J T*M.total≤m*M.Z T) :
    J F*M.total*prod (fun f=>M.den f-M.num f) (F.filter c)≤
      m*M.Z F*prod M.den (F.filter c) := by
  let N:=F.filter c
  let T:=F.filter (fun f=> !c f)
  have hp:(N++T).Perm F := conflicts_partition_perm (fun _=>c) 0 F
  have hg : LopGood M (N++T) := ⟨hp.nodup_iff.mpr hF.1,fun f hf=>hF.2 f (hp.mem_iff.mp hf)⟩
  have hl:(N++T).length≤F.length+1 := by rw [hp.length_eq]; omega
  have hr:=lop_ratio_chain M N T (F.length+1) hg hl (fun U _ hU=>lopsided_lll M U hU)
  rw [M.Z_perm _ _ hp] at hr
  have h1:=hmono F T (fun f hf=>(List.mem_filter.mp hf).1)
  have h2:=hlop T (fun f hf=>by
    have h:(!c f)=true := (List.mem_filter.mp hf).2
    cases hc:c f <;> simp_all)
  change J F*M.total*prod (fun f=>M.den f-M.num f) N≤m*M.Z F*prod M.den N
  calc
    _≤J T*M.total*prod (fun f=>M.den f-M.num f) N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _≤(m*M.Z T)*prod (fun f=>M.den f-M.num f) N := Nat.mul_le_mul_right _ h2
    _=m*(M.Z T*prod (fun f=>M.den f-M.num f) N) := by ac_rfl
    _≤m*(M.Z F*prod M.den N) := Nat.mul_le_mul_left _ hr
    _=_ := by ac_rfl

#print axioms lopsided_query
#print axioms lopsided_lll
end EP273.CliqueLLL

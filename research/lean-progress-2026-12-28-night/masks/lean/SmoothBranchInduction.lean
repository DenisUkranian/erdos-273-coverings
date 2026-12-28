import PeriodicOrbitKey
import ForcedLeafChecker
namespace EP273.SmoothBranchInduction
open EP273.PeriodicOrbitKey EP273.PeriodicOrbitDensity EP273.PrimePowerCoordinates EP273.EvenResidueOrbit EP273.FiniteFiberCounts EP273.ForcedCheckedCharge
set_option autoImplicit false
set_option maxHeartbeats 0
def keyOK (fs:List (Nat×Nat)) (a:Nat×Nat) : Prop :=
  0<a.1∧a.1%2=0∧a.1/2∣axisProd fs
def good (fs:List (Nat×Nat)) (threshold:Nat) (prev:List (Nat×Nat)) (allowed:Nat→Prop) : Prop :=
  ∀ tail:List (Nat×Nat),(tail.map Prod.fst).Nodup→
    (∀a∈tail,allowed a.1∧keyOK fs a)→
    2*axisProd fs*threshold≤1000000*residual (2*axisProd fs) (prev++tail)
theorem pull_front {α:Type} (a:α) (pre post:List α) :
    (pre++a::post).Perm (a::pre++post) := by
  induction pre with
  | nil=>exact List.Perm.refl _
  | cons x xs ih=>
    exact (List.Perm.cons x ih).trans (List.Perm.swap a x (xs++post))
theorem covered_perm (a b:List (Nat×Nat)) (h:a.Perm b) (x:Nat) :
    covered a x=covered b x := by
  unfold covered
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨y,hy,hv⟩;exact ⟨y,h.mem_iff.mp hy,hv⟩
  · rintro ⟨y,hy,hv⟩;exact ⟨y,h.mem_iff.mpr hy,hv⟩
theorem residual_perm (P:Nat) (a b:List (Nat×Nat)) (h:a.Perm b) :
    residual P a=residual P b := by
  unfold residual
  apply congrArg (count (List.range P))
  funext x
  rw [covered_perm a b h x]
theorem residual_mono_add (P:Nat) (prev tail:List (Nat×Nat)) (a:Nat×Nat) :
    residual P (prev++a::tail)≤residual P (prev++tail) := by
  unfold residual
  apply count_mono
  intro x hx hh
  simp only [covered,List.any_append,List.any_cons] at hh ⊢
  cases p:prev.any (fun a=>hit a x) <;> cases t:tail.any (fun a=>hit a x) <;> cases v:hit a x <;> simp_all

/-- One exact branch stage. Even if the actual family lacks the branch
modulus, inserting its class only reduces the residual. If it is present,
Nodup supplies a unique class; transport preserves the whole tail
modulus multiset and residual. Neither omission nor a representative
compression loses any possible chosen family. -/
theorem branch_good (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (threshold:Nat) (prev:List (Nat×Nat)) (allowed:Nat→Prop) (k:Key)
    (hk:check k=true) (hc:contextOK k prev=true)
    (hm:0<k.m) (he:k.m%2=0) (hd:k.m/2∣axisProd fs)
    (hp:∀a∈prev,keyOK fs a)
    (hbranch:∀r:Nat,good fs threshold (prev++[(k.m,representative k r)]) (fun m=>allowed m∧m≠k.m)) :
    good fs threshold prev allowed := by
  intro tail hnd ht
  let P:=2*axisProd fs
  by_cases existsM: k.m∈tail.map Prod.fst
  · obtain ⟨a,ha,ham⟩:=List.mem_map.mp existsM
    obtain ⟨pre,post,hEq⟩:=split_mem a tail ha
    let rest:=pre++post
    have hperm:tail.Perm (a::rest):=by rw [hEq];exact pull_front a pre post
    have hNodup:(a.1::rest.map Prod.fst).Nodup:= (List.Perm.nodup_iff (hperm.map Prod.fst)).mp hnd
    have hrest:∀u∈rest,allowed u.1∧keyOK fs u:=by
      intro u hu
      exact ht u (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hu)))
    obtain ⟨tail',hmods,hres⟩:=density_transport fs hAxes hN k hk prev rest hc hm he hd hp (fun a ha=>(hrest a ha).2) a.2
    have hnew:∀u∈tail',(allowed u.1∧u.1≠k.m)∧keyOK fs u:=by
      intro u hu
      have hm0:u.1∈tail'.map Prod.fst:=List.mem_map.mpr ⟨u,hu,rfl⟩
      rw [hmods] at hm0
      obtain ⟨w,hw,hwmod⟩:=List.mem_map.mp hm0
      have h1:=hrest w hw
      have hn:u.1≠k.m:=by
        intro hh
        have hz:¬a.1∈rest.map Prod.fst:=(List.nodup_cons.mp hNodup).1
        apply hz
        rwa [ham,←hh]
      refine ⟨⟨by rw [←hwmod]; exact h1.1,hn⟩,?_⟩
      unfold keyOK at *
      rw [←hwmod]
      exact h1.2
    have hn':(tail'.map Prod.fst).Nodup:=by rw [hmods];exact (List.nodup_cons.mp hNodup).2
    have hb:=hbranch a.2 tail' hn' hnew
    rw [List.append_assoc] at hb
    change P*threshold≤1000000*residual P (prev++(k.m,representative k a.2)::tail') at hb
    rw [hres] at hb
    have hx:a=(k.m,a.2):=Prod.ext ham rfl
    rw [←hx] at hb
    rw [residual_perm P (prev++tail) (prev++a::rest) (hperm.append_left prev)]
    exact hb
  · let r:=0
    obtain ⟨tail',hmods,hres⟩:=density_transport fs hAxes hN k hk prev tail hc hm he hd hp (fun a ha=>(ht a ha).2) r
    have hnew:∀u∈tail',(allowed u.1∧u.1≠k.m)∧keyOK fs u:=by
      intro u hu
      have hm0:u.1∈tail'.map Prod.fst:=List.mem_map.mpr ⟨u,hu,rfl⟩
      rw [hmods] at hm0
      obtain ⟨w,hw,hwmod⟩:=List.mem_map.mp hm0
      have h1:=ht w hw
      have hn:u.1≠k.m:=by intro hh;exact existsM (hh ▸ hm0)
      refine ⟨⟨by rw [←hwmod]; exact h1.1,hn⟩,?_⟩
      unfold keyOK at *
      rw [←hwmod]
      exact h1.2
    have hn':(tail'.map Prod.fst).Nodup:=by rw [hmods];exact hnd
    have hb:=hbranch r tail' hn' hnew
    rw [List.append_assoc] at hb
    change P*threshold≤1000000*residual P (prev++(k.m,representative k r)::tail') at hb
    rw [hres] at hb
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ (residual_mono_add P prev tail (k.m,r)))
end EP273.SmoothBranchInduction
#print axioms EP273.SmoothBranchInduction.branch_good

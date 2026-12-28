import SignedFiberCheck
import PeriodicProjectionRatio
namespace EP273.SignedProfileCheck
open EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.FiniteFiberCounts EP273.PeriodicProjectionRatio
set_option autoImplicit false
set_option maxHeartbeats 0
structure FiberRow where
  meets : List (Option Cylinder)
  value : Nat

def rowOK (P mask d r : Nat) (ts : List STerm) (w : FiberRow) : Bool :=
  fiberOK P ⟨d,r⟩ ts w.meets && decide (signedValue P mask ts w.meets=Int.ofNat w.value)

def checkFrom (P mask d : Nat) (ts : List STerm) (top second rep : Nat) : Nat→List FiberRow→Bool
  | _,[]=>true
  | r,w::ws=>rowOK P mask d r ts w && decide (w.value≤top ∧ (r≠rep→w.value≤second)) &&
      checkFrom P mask d ts top second rep (r+1) ws

structure Profile where
  d : Nat
  rows : List FiberRow
  top : Nat
  second : Nat
  rep : Nat

def profileOK (P mask : Nat) (ts : List STerm) (w : Profile) : Bool :=
  decide (0<w.d ∧ w.rows.length=w.d ∧ w.rep<w.d ∧ w.second≤w.top) &&
  checkFrom P mask w.d ts w.top w.second w.rep 0 w.rows

def stateLive (mask : Nat) (as : List Cylinder) (x : Nat) : Bool :=
  baseLive mask x&& !(as.any (fun a=>hit a x))

def stateFiber (P mask d r : Nat) (as : List Cylinder) : Nat :=
  count (List.range P) (fun x=>decide (x%d=r)&&stateLive mask as x)

theorem row_sound (P mask d r : Nat) (ts : List STerm) (w : FiberRow) (hd:0<d) (hr:r<d)
    (as : List Cylinder) (qss : List (List (Option Cylinder))) (hstate:replay as qss initial=some ts)
    (h:rowOK P mask d r ts w=true) : stateFiber P mask d r as=w.value := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have he:=actual_fiber_sound P mask ⟨d,r⟩ ⟨hd,hr⟩ as qss ts hstate w.meets h.1
  rw [h.2] at he
  have e:=Int.ofNat.inj he
  symm
  rw [e]
  unfold stateFiber fiber stateLive hit
  apply congrArg (count (List.range P))
  funext x
  generalize baseLive mask x=a
  generalize decide (x%d=r)=b
  generalize as.any (fun a=>decide (x%a.m=a.r))=c
  cases a <;> cases b <;> cases c <;> decide

theorem checkFrom_at (P mask d : Nat) (ts : List STerm) (top second rep i : Nat) (ws : List FiberRow)
    (h:checkFrom P mask d ts top second rep i ws=true) (j:Nat) (hj:j<ws.length) :
    rowOK P mask d (i+j) ts ws[j]=true ∧ ws[j].value≤top ∧ (i+j≠rep→ws[j].value≤second) := by
  induction ws generalizing i j with
  | nil=>simp at hj
  | cons w ws ih=>
    simp only [checkFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero=>simpa using h.1
    | succ j=>
      have e:i+(j+1)=i+1+j:=by omega
      rw [e]
      exact ih (i+1) h.2 j (by simpa using hj)

theorem profile_sound (P mask : Nat) (ts : List STerm) (w : Profile)
    (as : List Cylinder) (qss : List (List (Option Cylinder))) (hstate:replay as qss initial=some ts)
    (h:profileOK P mask ts w=true) :
    0<w.d ∧ w.rep<w.d ∧ w.second≤w.top ∧
    ∀ r<w.d, ∃ j:r<w.rows.length, stateFiber P mask w.d r as=w.rows[r].value ∧
      stateFiber P mask w.d r as≤w.top ∧ (r≠w.rep→stateFiber P mask w.d r as≤w.second) := by
  simp only [profileOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2.2.1,h.1.2.2.2,?_⟩
  intro r hr
  have j:r<w.rows.length:=by rw [h.1.2.1];exact hr
  have hx:=checkFrom_at P mask w.d ts w.top w.second w.rep 0 w.rows h.2 r j
  simp only [Nat.zero_add] at hx
  have he:=row_sound P mask w.d r ts w.rows[r] h.1.1 hr as qss hstate hx.1
  refine ⟨j,he,?_,?_⟩
  · rw [he];exact hx.2.1
  · intro hn;rw [he];exact hx.2.2 hn

theorem state_period (L mask : Nat) (as : List Cylinder) (hH:H∣L) (hAs:∀a∈as,a.m∣L) (x : Nat) :
    stateLive mask as (x%L)=stateLive mask as x := by
  unfold stateLive baseLive
  rw [Nat.mod_mod_of_dvd x hH]
  have he : as.any (fun a=>hit a (x%L))=as.any (fun a=>hit a x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨a,ha,he⟩;exact ⟨a,ha,by simpa [hit,Nat.mod_mod_of_dvd x (hAs a ha)] using he⟩
    · rintro ⟨a,ha,he⟩;exact ⟨a,ha,by simpa [hit,Nat.mod_mod_of_dvd x (hAs a ha)] using he⟩
  rw [he]

theorem state_projected (P L mask d r : Nat) (as : List Cylinder) (hL:0<L) (hd:0<d) (hr:r<d)
    (hP:L.lcm d∣P) :
    classCount P L d r (stateLive mask as)=stateFiber L mask (L.gcd d) (r%(L.gcd d)) as*(P/(L.lcm d)) := by
  rw [class_count P L d r hL hd hr hP (stateLive mask as)]
  rfl

/-- Actual group maximum and second maximum from a kernel-checked exact
profile of the smaller literal live period. Larger projected moduli
repeat fibers, so their safe second maximum is the top. -/
theorem group_profile_bound (P L mask d : Nat) (ts : List STerm) (w : Profile)
    (as : List Cylinder) (qss : List (List (Option Cylinder))) (hstate:replay as qss initial=some ts)
    (h:profileOK L mask ts w=true) (hL:0<L) (hd:0<d) (hP:L.lcm d∣P) (hg:w.d=L.gcd d) :
    w.rep<d ∧ (∀ r<d,classCount P L d r (stateLive mask as)≤w.top*(P/(L.lcm d))) ∧
    ∀ r<d,r≠w.rep→classCount P L d r (stateLive mask as)≤(if L.gcd d<d then w.top else w.second)*(P/(L.lcm d)) := by
  have hh:=profile_sound L mask ts w as qss hstate h
  have hgd : L.gcd d≤d := Nat.le_of_dvd hd (Nat.gcd_dvd_right L d)
  have hrep := Nat.lt_of_lt_of_le hh.2.1 (by rw [hg];exact hgd)
  refine ⟨hrep,?_,?_⟩
  · intro r hr
    rw [state_projected P L mask d r as hL hd hr hP,←hg]
    obtain ⟨_,_,ht,_⟩:=hh.2.2.2 (r%w.d) (Nat.mod_lt _ hh.1)
    exact Nat.mul_le_mul_right _ ht
  · intro r hr hn
    rw [state_projected P L mask d r as hL hd hr hP,←hg]
    obtain ⟨_,_,ht,hs⟩:=hh.2.2.2 (r%w.d) (Nat.mod_lt _ hh.1)
    by_cases hlt:w.d<d
    · rw [if_pos hlt];exact Nat.mul_le_mul_right _ ht
    · rw [if_neg hlt]
      have he:w.d=d:=by rw [←hg] at hgd;omega
      have ee:r%w.d=r:=Nat.mod_eq_of_lt (he.symm ▸ hr)
      exact Nat.mul_le_mul_right _ (hs (by rwa [ee]))
end EP273.SignedProfileCheck
#print axioms EP273.SignedProfileCheck.profile_sound
#print axioms EP273.SignedProfileCheck.group_profile_bound

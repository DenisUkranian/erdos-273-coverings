import SignedStateProjection
import PeriodicProjectionRatio
import FiniteFiberCounts
namespace EP273.SignedFiberCheck
open EP273.SignedStateProjection EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.SignedCylinderExpansion
set_option autoImplicit false
set_option maxHeartbeats 0

def baseLive (mask : Nat) (x : Nat) : Bool := mask.testBit (x%H)

def fiber (mask : Nat) (a : Cylinder) (x : Nat) : Bool := baseLive mask x&&hit a x

def termList (ts : List STerm) : List (EP273.SignedCylinderExpansion.Term Nat) := ts.map (fun t=>(t.sign,hit t.c))

theorem eval_eq (ts : List STerm) (x : Nat) : evalTerms (termList ts) x=eval ts x := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [termList,evalTerms,eval,←ih]

theorem count_eq_nat (xs : List Nat) (f : Nat→Bool) :
    EP273.SignedCylinderExpansion.count xs f=Int.ofNat (EP273.FiniteFiberCounts.count xs f) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [EP273.SignedCylinderExpansion.count,EP273.FiniteFiberCounts.count_cons,ih]
    cases h:f x <;> simp [h]

def projectedTerm (P mask : Nat) : Option Cylinder→Nat
  | none=>0
  | some c=>basisCount mask (H.gcd c.m) (c.r%(H.gcd c.m))*(P/(H.lcm c.m))

def fiberOK (P : Nat) (a : Cylinder) : List STerm→List (Option Cylinder)→Bool
  | [],[]=>true
  | t::ts,q::qs=>decide (valid t.c) && meetOK t.c a q &&
      (match q with | none=>true | some c=>decide (valid c ∧ H.lcm c.m∣P)) && fiberOK P a ts qs
  | _,_=>false

def signedValue (P mask : Nat) : List STerm→List (Option Cylinder)→Int
  | t::ts,q::qs=>t.sign*Int.ofNat (projectedTerm P mask q)+signedValue P mask ts qs
  | _,_=>0

def periodValid (P : Nat) : Option Cylinder→Prop
  | none=>True
  | some c=>valid c ∧ H.lcm c.m∣P

theorem term_value_sound (P mask : Nat) (t : STerm) (a : Cylinder) (q : Option Cylinder) (ht:valid t.c) (ha:valid a)
    (h:meetOK t.c a q=true) (hp:periodValid P q) :
    projectedTerm P mask q=EP273.FiniteFiberCounts.count (List.range P) (fun x=>hit t.c x&&fiber mask a x) := by
  have he : (fun x=>hit t.c x&&fiber mask a x)=(fun x=>meetHit q x&&baseLive mask x) := by
    funext x
    rw [meet_sound t.c a ht ha q h x]
    unfold fiber
    cases h1:hit t.c x <;> cases h2:hit a x <;> cases h3:baseLive mask x <;> decide
  rw [he]
  cases q with
  | none=>
    simp only [meetHit,projectedTerm,Bool.false_and,EP273.FiniteFiberCounts.count]
    have e:((List.range P).filter fun _=>false)=[]:=List.filter_eq_nil_iff.mpr (by simp)
    rw [e];rfl
  | some c=>
    change valid c ∧ H.lcm c.m∣P at hp
    change basisCount mask (H.gcd c.m) (c.r%(H.gcd c.m))*(P/(H.lcm c.m))=
      ((List.range P).filter (fun x=>decide (x%c.m=c.r)&&mask.testBit (x%H))).length
    exact (root_group_count P c.m c.r mask hp.1.1 hp.1.2 hp.2).symm

theorem signedValue_sound (P mask : Nat) (a : Cylinder) (ha:valid a) (ts : List STerm) (qs : List (Option Cylinder))
    (h:fiberOK P a ts qs=true) :
    signedValue P mask ts qs=signedCount (termList ts) (List.range P) (fiber mask a) := by
  induction ts generalizing qs with
  | nil=>cases qs <;> simp [fiberOK,signedValue,termList,signedCount] at h ⊢
  | cons t ts ih=>
    cases qs with
    | nil=>simp [fiberOK] at h
    | cons q qs=>
      simp only [fiberOK,Bool.and_eq_true,decide_eq_true_eq] at h
      have hp : periodValid P q := by
        cases q with
        | none=>trivial
        | some c=>
          change valid c ∧ H.lcm c.m∣P
          exact of_decide_eq_true h.1.2
      have hv:=term_value_sound P mask t a q h.1.1.1 ha h.1.1.2 hp
      simp only [signedValue,termList,List.map_cons,signedCount]
      rw [ih qs h.2, hv,←count_eq_nat]
      rfl

theorem pointwise_replay (xs : List Nat) (mask : Nat) (a : Cylinder) (as : List Cylinder) (qss : List (List (Option Cylinder)))
    (us : List STerm) (hr:replay as qss initial=some us) :
    pointwiseSum (termList us) xs (fiber mask a)=Int.ofNat (EP273.FiniteFiberCounts.count xs (fun x=>fiber mask a x&& !(as.any (fun q=>hit q x)))) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [pointwiseSum,eval_eq,initial_replay as qss us hr x,EP273.FiniteFiberCounts.count_cons,ih]
    cases h:fiber mask a x <;> cases h':as.any (fun q=>hit q x) <;> simp [h,h']

/-- A verified signed-state and compatible CRT fiber witness list gives
the exact actual finite projected count of the literal root mask after
all chosen branch residues. This is the semantic checker interface for
non-root source nodes, not an asserted scalar maximum. -/
theorem actual_fiber_sound (P mask : Nat) (a : Cylinder) (ha:valid a) (as : List Cylinder)
    (qss : List (List (Option Cylinder))) (us : List STerm) (hr:replay as qss initial=some us)
    (qs : List (Option Cylinder)) (hf:fiberOK P a us qs=true) :
    signedValue P mask us qs=Int.ofNat (EP273.FiniteFiberCounts.count (List.range P) (fun x=>fiber mask a x&& !(as.any (fun q=>hit q x)))) := by
  rw [signedValue_sound P mask a ha us qs hf,signedCount_eq_pointwise]
  exact pointwise_replay _ mask a as qss us hr
end EP273.SignedFiberCheck
#print axioms EP273.SignedFiberCheck.actual_fiber_sound

import SignedCylinderExpansion
import RootProjectionCRT
import PeriodicProjectionRatio
namespace EP273.SignedStateProjection
open EP273.Reduction EP273.RootSmoothReflection EP273.RootProjectionCRT
set_option autoImplicit false
set_option maxHeartbeats 0
structure Cylinder where
  m : Nat
  r : Nat
  deriving DecidableEq

def valid (a : Cylinder) : Prop := 0<a.m ∧ a.r<a.m
instance (a : Cylinder) : Decidable (valid a) := by unfold valid;infer_instance

def hit (a : Cylinder) (x : Nat) : Bool := decide (x%a.m=a.r)

def meetOK (a b : Cylinder) : Option Cylinder→Bool
  | none=>decide (a.r%(a.m.gcd b.m)≠b.r%(a.m.gcd b.m))
  | some c=>decide (c.m=a.m.lcm b.m ∧ c.r<c.m ∧ c.r%a.m=a.r ∧ c.r%b.m=b.r)

def meetHit (q : Option Cylinder) (x : Nat) : Bool := match q with
  | none=>false
  | some c=>hit c x

theorem meet_sound (a b : Cylinder) (ha:valid a) (hb:valid b) (q:Option Cylinder) (h:meetOK a b q=true) (x : Nat) :
    meetHit q x=(hit a x&&hit b x) := by
  cases q with
  | none=>
    have hn : a.r%(a.m.gcd b.m)≠b.r%(a.m.gcd b.m) := of_decide_eq_true h
    apply Bool.eq_iff_iff.mpr
    simp only [meetHit,Bool.false_eq_true,Bool.and_eq_true,hit,decide_eq_true_eq,false_iff]
    rintro ⟨ha',hb'⟩
    apply hn
    rw [←ha',←hb',Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left _ _),Nat.mod_mod_of_dvd x (Nat.gcd_dvd_right _ _)]
  | some c=>
    have hh : c.m=a.m.lcm b.m ∧ c.r<c.m ∧ c.r%a.m=a.r ∧ c.r%b.m=b.r := of_decide_eq_true h
    have hcm:0<c.m := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [meetHit,hit,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro hx
      have hd1:a.m∣c.m:=by rw [hh.1];exact Nat.dvd_lcm_left _ _
      have hd2:b.m∣c.m:=by rw [hh.1];exact Nat.dvd_lcm_right _ _
      exact ⟨by rw [←Nat.mod_mod_of_dvd x hd1,hx,hh.2.2.1],by rw [←Nat.mod_mod_of_dvd x hd2,hx,hh.2.2.2]⟩
    · rintro ⟨hx,hy⟩
      have hd1:a.m∣c.m:=by rw [hh.1];exact Nat.dvd_lcm_left _ _
      have hd2:b.m∣c.m:=by rw [hh.1];exact Nat.dvd_lcm_right _ _
      have h1:(x%c.m)%a.m=c.r%a.m:=by rw [Nat.mod_mod_of_dvd x hd1,hx,hh.2.2.1]
      have h2:(x%c.m)%b.m=c.r%b.m:=by rw [Nat.mod_mod_of_dvd x hd2,hy,hh.2.2.2]
      exact noncoprime_crt_unique a.m b.m (x%c.m) c.r (by rw [←hh.1];exact Nat.mod_lt x hcm) (by rw [←hh.1];exact hh.2.1) h1 h2

structure STerm where
  c : Cylinder
  sign : Int
  deriving DecidableEq

def eval (ts : List STerm) (x : Nat) : Int :=
  match ts with
  | []=>0
  | t::rs=>(if hit t.c x then t.sign else 0)+eval rs x

def negTerms : List STerm→List (Option Cylinder)→List STerm
  | t::ts,some c::qs=>⟨c,-t.sign⟩::negTerms ts qs
  | _::ts,none::qs=>negTerms ts qs
  | _,_=>[]

def stepOK (a : Cylinder) : List STerm→List (Option Cylinder)→Bool
  | [],[]=>true
  | t::ts,q::qs=>decide (valid t.c) && meetOK t.c a q && stepOK a ts qs
  | _,_=>false

def update (ts : List STerm) (qs : List (Option Cylinder)) : List STerm := ts++negTerms ts qs

theorem eval_append (ts us : List STerm) (x : Nat) : eval (ts++us) x=eval ts x+eval us x := by
  induction ts with
  | nil=>simp [eval]
  | cons t ts ih=>simp [eval,ih,Int.add_assoc]

theorem eval_neg (a : Cylinder) (ha:valid a) (ts : List STerm) (qs : List (Option Cylinder))
    (h:stepOK a ts qs=true) (x : Nat) : eval (negTerms ts qs) x=if hit a x then -eval ts x else 0 := by
  induction ts generalizing qs with
  | nil=>cases qs <;> simp [stepOK,negTerms,eval] at h ⊢
  | cons t ts ih=>
    cases qs with
    | nil=>simp [stepOK] at h
    | cons q qs=>
      simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at h
      have ht:=meet_sound t.c a h.1.1 ha q h.1.2 x
      have hrec:=ih qs h.2
      cases q with
      | none=>
        change false=(hit t.c x&&hit a x) at ht
        simp only [negTerms,eval,hrec]
        cases ha':hit a x <;> cases ht':hit t.c x <;> simp [ha',ht'] at ht ⊢
      | some c=>
        change hit c x=(hit t.c x&&hit a x) at ht
        simp only [negTerms,eval,ht,hrec]
        cases ha':hit a x <;> cases ht':hit t.c x <;> simp [ha',ht'] <;> omega

theorem update_sound (a : Cylinder) (ha:valid a) (ts : List STerm) (qs : List (Option Cylinder))
    (h:stepOK a ts qs=true) (x : Nat) : eval (update ts qs) x=if hit a x then 0 else eval ts x := by
  rw [update,eval_append,eval_neg a ha ts qs h x]
  cases he:hit a x <;> simp [he] <;> omega

/-- The checked signed step list represents exactly deletion by the
literal sequence of chosen modulus/residue cylinders. -/
def replay : List Cylinder→List (List (Option Cylinder))→List STerm→Option (List STerm)
  | [],[],ts=>some ts
  | a::as,qs::rest,ts=>if decide (valid a)&&stepOK a ts qs then replay as rest (update ts qs) else none
  | _,_,_=>none

theorem replay_sound (as : List Cylinder) (qss : List (List (Option Cylinder))) (ts us : List STerm)
    (h:replay as qss ts=some us) (x : Nat) :
    eval us x=if as.any (fun a=>hit a x) then 0 else eval ts x := by
  induction as generalizing qss ts with
  | nil=>cases qss <;> simp [replay] at h <;> subst us <;> rfl
  | cons a as ih=>
    cases qss with
    | nil=>simp [replay] at h
    | cons qs qss=>
      simp only [replay] at h
      split at h
      next hh=>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
        rw [ih qss (update ts qs) h,update_sound a hh.1 ts qs hh.2 x,List.any_cons]
        cases ha':hit a x <;> cases hs':as.any (fun a=>hit a x) <;> simp [ha',hs']
      next=>contradiction

def initial : List STerm := [⟨⟨1,0⟩,1⟩]

theorem initial_replay (as : List Cylinder) (qss : List (List (Option Cylinder))) (us : List STerm)
    (h:replay as qss initial=some us) (x : Nat) :
    eval us x=if as.any (fun a=>hit a x) then 0 else 1 := by
  rw [replay_sound as qss initial us h x]
  simp [initial,eval,hit,Nat.mod_one]
end EP273.SignedStateProjection
#print axioms EP273.SignedStateProjection.meet_sound
#print axioms EP273.SignedStateProjection.initial_replay

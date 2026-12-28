import OrbitKeyCheck
namespace EP273.PeriodicOrbitKey
open EP273.OrbitKeyCheck EP273.EvenResidueOrbit EP273.PeriodicOrbitDensity EP273.Reduction EP273.PrimePowerCoordinates
set_option autoImplicit false
set_option maxHeartbeats 0
structure Key where
  m : Nat
  period : Nat
  tests : List Test
  reps : List Nat

def check (k : Key) : Bool :=
  decide (0<k.period ∧ k.period∣k.m ∧ k.period%2=0 ∧ k.reps.length=k.period) &&
  k.tests.all (fun t=>decide (2*t.g∣k.period)) && mapCheck k.m k.tests 0 k.reps

def representative (k : Key) (r : Nat) : Nat := (k.reps[r%k.period]?).getD 0

theorem sig_periodic (t : Test) (p r : Nat) (hp:2*t.g∣p) : sig t (r%p)=sig t r := by
  unfold sig
  by_cases hg:1<t.g
  · have h:=Nat.mod_mod_of_dvd r hp
    obtain ⟨hpar,hhalf⟩:=(even_congruence (r%p) r t.g (by omega)).mp h
    unfold modularDiff
    rw [hpar,hhalf]
  · simp [hg]

theorem rep_sound (k : Key) (h:check k=true) (r:Nat) :
    representative k r<k.m ∧ r%2=representative k r%2 ∧ ∀ t∈k.tests,sig t r=sig t (representative k r) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hper:=h.1.1.1
  have hr:r%k.period<k.reps.length:=by rw [h.1.1.2.2.2];exact Nat.mod_lt _ hper
  have hh:=map_at k.m k.tests 0 k.reps h.2 (r%k.period) hr
  simp only [Nat.zero_add] at hh
  unfold representative
  rw [List.getElem?_eq_getElem hr,Option.getD_some]
  have h2:2∣k.period:=Nat.dvd_of_mod_eq_zero h.1.1.2.2.1
  refine ⟨hh.1,?_,?_⟩
  · rw [←hh.2.1,Nat.mod_mod_of_dvd r h2]
  · intro t ht
    have ht':2*t.g∣k.period:=of_decide_eq_true (List.all_eq_true.mp h.1.2 t ht)
    rw [←sig_periodic t k.period r ht']
    exact hh.2.2 t ht

def contextOK (k:Key) (prev:List (Nat×Nat)) : Bool := prev.all (fun a=>decide ((normalize k.m a).g≤1 ∨ normalize k.m a∈k.tests))

theorem context_signature (k:Key) (h:check k=true) (prev:List (Nat×Nat)) (hc:contextOK k prev=true) (r:Nat) :
    representative k r<k.m ∧ r%2=representative k r%2 ∧
    ∀ a∈prev,cppSignature k.m r a.1 a.2=cppSignature k.m (representative k r) a.1 a.2 := by
  obtain ⟨h1,h2,h3⟩:=rep_sound k h r
  refine ⟨h1,h2,?_⟩
  intro a ha
  have hh:(normalize k.m a).g≤1 ∨ normalize k.m a∈k.tests:=of_decide_eq_true (List.all_eq_true.mp hc a ha)
  rw [←normalized_sig,←normalized_sig]
  rcases hh with hh|hh
  · unfold sig
    have hno:¬1<(normalize k.m a).g:=by omega
    simp [hno]
  · exact h3 _ hh

theorem density_transport (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (k:Key) (h:check k=true) (prev tail:List (Nat×Nat)) (hc:contextOK k prev=true)
    (hm:0<k.m) (he:k.m%2=0) (hdiv:k.m/2∣axisProd fs)
    (hd:∀a∈prev,0<a.1 ∧ a.1%2=0 ∧ a.1/2∣axisProd fs)
    (ht:∀a∈tail,0<a.1 ∧ a.1%2=0 ∧ a.1/2∣axisProd fs) (r:Nat) :
    ∃ tail',tail'.map Prod.fst=tail.map Prod.fst ∧
      residual (2*axisProd fs) (prev++(k.m,representative k r)::tail')=residual (2*axisProd fs) (prev++(k.m,r)::tail) := by
  obtain ⟨_,hpar,hsg⟩:=context_signature k h prev hc r
  exact orbit_residual_transport fs hAxes hN k.m r (representative k r) hm he hdiv hpar prev tail hd ht hsg
end EP273.PeriodicOrbitKey
#print axioms EP273.PeriodicOrbitKey.density_transport

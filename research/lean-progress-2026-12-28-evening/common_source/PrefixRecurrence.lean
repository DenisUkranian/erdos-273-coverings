import PrefixCore
import PrefixGate

/-! Integer reconstruction of the E/D recurrence in the raw prefix
checker: the source uses sparse exact-v atoms and a dense residue table,
both indexed by the exact prior divisor count N.  This file establishes
mass soundness of the conservative grouped transitions, including
cutoffs, p-adic annulus weights, and geometric missing budget. -/
namespace EP273.PrefixRecurrence
open EP273.ConditionalHinge
open EP273.PrefixCore
set_option autoImplicit false

/-- Exact numerator of the capped valuation law clipped at e=3.
The denominator is d*q³. -/
def annulus3 (q c d e : Nat) : Nat :=
  match e with
  | 0 => (d*q-c)*q*q
  | 1 => c*(q-1)*q
  | 2 => c*(q-1)
  | 3 => c
  | _ => 0

def annDen (q d : Nat) : Nat := d*q*q*q

theorem annulus3_tail2 (q c d : Nat) (hq : 1≤q) :
    annulus3 q c d 2+annulus3 q c d 3=c*q := by
  simp only [annulus3]
  calc
    _ = c*((q-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ = c*q := by rw [Nat.sub_add_cancel hq]

theorem annulus3_tail1 (q c d : Nat) (hq : 1≤q) :
    annulus3 q c d 1+annulus3 q c d 2+annulus3 q c d 3=c*q*q := by
  have h := annulus3_tail2 q c d hq
  rw [Nat.add_assoc,h]
  simp only [annulus3]
  have he : c*(q-1)*q+c*q=c*q*q := by
    calc
      _ = (c*(q-1)+c)*q := by rw [Nat.add_mul]
      _ = c*q*q := by
        have hz : c*(q-1)+c=c*q := by
          calc
            _ = c*((q-1)+1) := by simp [Nat.mul_add]
            _ = c*q := by rw [Nat.sub_add_cancel hq]
        rw [hz]
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he

theorem annulus3_total (q c d : Nat) (hq : 1≤q) (hc : c≤d*q) :
    annulus3 q c d 0+annulus3 q c d 1+annulus3 q c d 2+
      annulus3 q c d 3=annDen q d := by
  rw [Nat.add_assoc,Nat.add_assoc,←Nat.add_assoc (annulus3 q c d 1),
    annulus3_tail1 q c d hq]
  simp only [annulus3,annDen]
  rw [←Nat.add_mul,←Nat.add_mul,Nat.sub_add_cancel hc]

def moment3 (q c d : Nat) : Nat :=
  annulus3 q c d 0+2*annulus3 q c d 1+
    3*annulus3 q c d 2+4*annulus3 q c d 3

theorem moment3_identity (q c d : Nat) (hq : 1≤q) (hc : c≤d*q) :
    moment3 q c d=annDen q d+c*q*q+c*q+c := by
  have h0 := annulus3_total q c d hq hc
  have h1 := annulus3_tail1 q c d hq
  have h2 := annulus3_tail2 q c d hq
  have h3 : annulus3 q c d 3=c := rfl
  unfold moment3
  omega

/-- The omitted higher annuli are charged against the complete Euler
first moment 1+(c/d)/(q-1), not a truncated arithmetic assumption. -/
theorem moment3_le_euler (q c d : Nat) (hq : 1<q) (hc : c≤d*q) :
    (q-1)*moment3 q c d≤(d*(q-1)+c)*q*q*q := by
  rw [moment3_identity q c d (by omega) hc]
  have hgeom : (q-1)*(q*q+q+1)+1=q*q*q := by
    have hq' : q=(q-1)+1 := by omega
    have h1 : (q-1)*q+q=q*q := by
      calc
        _ = ((q-1)+1)*q := by simp [Nat.add_mul]
        _ = q*q := by rw [Nat.sub_add_cancel (by omega : 1≤q)]
    have h2 : (q-1)*(q*q)+q*q=q*q*q := by
      calc
        _ = ((q-1)+1)*(q*q) := by simp [Nat.add_mul]
        _ = q*q*q := by rw [Nat.sub_add_cancel (by omega : 1≤q),Nat.mul_assoc]
    have h3 : q-1+1=q := by omega
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  have hh : (q-1)*(q*q+q+1)≤q*q*q := by omega
  have h := Nat.mul_le_mul_left c hh
  have h0 : (q-1)*(annDen q d + c*q*q+c*q+c) =
      d*(q-1)*q*q*q+c*((q-1)*(q*q+q+1)) := by
    simp only [annDen,Nat.mul_add,Nat.add_mul]
    simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  rw [h0,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_left (by simpa [Nat.mul_assoc] using h) _

/-- Every source annulus is rounded downward. -/
def lowerAnnulus (q c d S e : Nat) : Nat :=
  S*annulus3 q c d e/annDen q d

theorem lowerAnnulus_sound (q c d S e : Nat) :
    annDen q d*lowerAnnulus q c d S e≤S*annulus3 q c d e :=
  floor_le _ _

/-- Exact denominator equality for source exponent formulas 0..3. -/
theorem annulus0_source (q c d S : Nat) (hq : 0<q) (hd : 0<d) :
    lowerAnnulus q c d S 0=S*(d*q-c)/(d*q) := by
  unfold lowerAnnulus annulus3 annDen
  have h1 : S*((d*q-c)*q*q)= (S*(d*q-c))*(q*q) := by simp [Nat.mul_assoc]
  have h2 : d*q*q*q=(d*q)*(q*q) := by simp [Nat.mul_assoc]
  rw [h1,h2]
  exact Nat.mul_div_mul_right _ _ (Nat.mul_pos hq hq)

theorem annulus1_source (q c d S : Nat) (hq : 0<q) :
    lowerAnnulus q c d S 1=S*c*(q-1)/(d*q*q) := by
  unfold lowerAnnulus annulus3 annDen
  have he : S*(c*(q-1)*q)=S*c*(q-1)*q := by simp [Nat.mul_assoc]
  rw [he]
  exact Nat.mul_div_mul_right _ _ hq

theorem annulus2_source (q c d S : Nat) :
    lowerAnnulus q c d S 2=S*c*(q-1)/(d*q*q*q) := by simp [lowerAnnulus,annulus3,annDen,Nat.mul_assoc]
theorem annulus3_source (q c d S : Nat) :
    lowerAnnulus q c d S 3=S*c/(d*q*q*q) := rfl

/-- Each source key fans out to all e+1 divisor powers; the exact
divisor count becomes N(e+1), even after residue collisions. -/
def fanout (keys : List PriorKey) (W cut q e : Nat) : List (PriorKey×PriorKey) :=
  keys.flatMap (fun k => (List.range (e+1)).map (fun j => (k,nextKey W cut q e j k)))

theorem fanout_sound (keys : List PriorKey) (W cut q e : Nat)
    (z : PriorKey×PriorKey) (hz : z∈fanout keys W cut q e)
    (N actual : Nat) (h : nextKeyRep W z.1 N actual) :
    ∃ j≤e,nextKeyRep W z.2 (N*(e+1)) (actual*q^j) := by
  unfold fanout at hz
  obtain ⟨k,hk,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hz
  have hlt := List.mem_range.mp hj
  have hh : nextKeyRep W k N actual := by simpa [←he] using h
  refine ⟨j,by omega,?_⟩
  rw [←he]
  exact nextKey_sound W cut q e j N actual k hh

def isExact (k : PriorKey) : Bool :=
  match k.v with
  | .exact _ => true
  | .residue _ => false

/-- All fanout pairs retained in one destination bucket and source
type. The exact and residue branches partition the original source. -/
def bucketRows (keys : List PriorKey) (W cut q e : Nat)
    (dest : PriorKey) (ex : Bool) : List (PriorKey×PriorKey) :=
  (fanout keys W cut q e).filter (fun z => decide (z.2=dest) && (isExact z.1==ex))

/-- E rounds a per-source product (possibly repeated for distinct j
leading to the same residue); D rounds once after residue aggregation.
No lower atom is counted twice beyond the actual divisor multiplicity. -/
def stepE (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q e a S : Nat) (dest : PriorKey) : Nat :=
  wt (bucketRows keys W cut q e dest true) (fun z => roundedProduct (w z.1) a S)

def stepD (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q e a S : Nat) (dest : PriorKey) : Nat :=
  groupRound (bucketRows keys W cut q e dest false) (fun z => w z.1) a S

def exactStep (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q e a : Nat) (dest : PriorKey) (ex : Bool) : Nat :=
  wt (bucketRows keys W cut q e dest ex) (fun z => w z.1*a)

theorem stepE_sound (keys : List PriorKey) (w v : PriorKey→Nat)
    (W cut q e a b S : Nat) (dest : PriorKey) (ha : a≤b)
    (hw : ∀ k,w k≤v k) :
    S*stepE keys w W cut q e a S dest≤exactStep keys v W cut q e b dest true := by
  apply sum_rounds_lower
  intro z hz
  exact roundedProduct_lower (w z.1) a (v z.1) b S (hw z.1) ha

theorem stepD_sound (keys : List PriorKey) (w v : PriorKey→Nat)
    (W cut q e a b S : Nat) (dest : PriorKey) (ha : a≤b)
    (hw : ∀ k,w k≤v k) :
    S*stepD keys w W cut q e a S dest≤exactStep keys v W cut q e b dest false := by
  apply groupRound_lower
  · exact ha
  · intro z _
    exact hw z.1

/-- At a fixed destination N'=N(e+1), the source N is determined by e.
Thus grouping by e and destination matches the dense D update. -/
theorem sourceN_unique (N1 N2 e : Nat) (h : N1*(e+1)=N2*(e+1)) :
    N1=N2 := by
  have ht : 0<e+1 := by omega
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h) ht)
    (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h.symm) ht)

def retainedStep (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q S K : Nat) (a : Nat→Nat) (dest : PriorKey) : Nat :=
  if dest.N≤K then
    wt [0,1,2,3] (fun e => stepE keys w W cut q e (a e) S dest+
      stepD keys w W cut q e (a e) S dest)
  else 0

def idealStep (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q : Nat) (a : Nat→Nat) (dest : PriorKey) : Nat :=
  wt [0,1,2,3] (fun e => exactStep keys w W cut q e (a e) dest true+
    exactStep keys w W cut q e (a e) dest false)

theorem retainedStep_sound (keys : List PriorKey) (w v : PriorKey→Nat)
    (W cut q S K : Nat) (a b : Nat→Nat) (dest : PriorKey)
    (hw : ∀ k,w k≤v k) (ha : ∀ e,a e≤b e) :
    S*retainedStep keys w W cut q S K a dest≤idealStep keys v W cut q b dest := by
  unfold retainedStep
  split
  next h =>
    apply sum_rounds_lower
    intro e he
    rw [Nat.mul_add]
    exact Nat.add_le_add (stepE_sound keys w v W cut q e (a e) (b e) S dest (ha e) hw)
      (stepD_sound keys w v W cut q e (a e) (b e) S dest (ha e) hw)
  next => simp

/-- Sound arbitrary-depth transition certificate: each checked round
can use a different exact upper cut, q, representation scale, and
annulus law, but missing states are never treated as impossible. -/
def checkStep (keys : List PriorKey) (w : PriorKey→Nat)
    (W cut q S K : Nat) (a : Nat→Nat) (dest : PriorKey) (reported : Nat) : Bool :=
  decide (reported≤retainedStep keys w W cut q S K a dest)

theorem checkStep_sound (keys : List PriorKey) (w v : PriorKey→Nat)
    (W cut q S K : Nat) (a b : Nat→Nat) (dest : PriorKey) (reported : Nat)
    (hw : ∀ k,w k≤v k) (ha : ∀ e,a e≤b e)
    (h : checkStep keys w W cut q S K a dest reported=true) :
    S*reported≤idealStep keys v W cut q b dest := by
  have hrep : reported≤retainedStep keys w W cut q S K a dest := of_decide_eq_true h
  exact Nat.le_trans (Nat.mul_le_mul_left _ hrep)
    (retainedStep_sound keys w v W cut q S K a b dest hw ha)

/-- Explicit finite geometric bound for all higher powers. For a
stage of actual finite valuation E, the full infinite tail is a
uniform bound, independent of E. -/
def geom : Nat→Nat→Nat
  | _,0=>0
  | q,n+1=>q*geom q n+1

theorem geom_telescopes (q n : Nat) (hq : 1≤q) :
    (q-1)*geom q n+1=q^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    have h1 : (q-1)*(q*geom q n)=q*((q-1)*geom q n) := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [h1,Nat.add_assoc,Nat.sub_add_cancel hq]
    calc
      _ = q*((q-1)*geom q n+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = q^n*q := by rw [ih,Nat.mul_comm]

theorem geom_upper (q n : Nat) (hq : 1≤q) :
    (q-1)*geom q n≤q^n := by
  have h := geom_telescopes q n hq
  omega

/-- Kernel-checked small actual atom example: q31, c=5/3, SP=4096. -/
example : lowerAnnulus 31 5 3 4096 0=3875 := by decide
example : lowerAnnulus 31 5 3 4096 1=213 := by decide
example : lowerAnnulus 31 5 3 4096 2=6 := by decide
example : lowerAnnulus 31 5 3 4096 3=0 := by decide

#print axioms annulus3_total
#print axioms moment3_le_euler
#print axioms lowerAnnulus_sound
#print axioms fanout_sound
#print axioms retainedStep_sound
#print axioms checkStep_sound
#print axioms geom_upper
end EP273.PrefixRecurrence

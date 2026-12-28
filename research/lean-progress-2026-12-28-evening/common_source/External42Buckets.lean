import External42CoefficientWord
import External42Budget

/-! Exact scalar source Bucket::charge, prefix, saturation and E-task
partition arithmetic for external42 common.cpp. Source charges round
each atom independently at SP/Q=16 before aggregation (never rounded
after grouping). -/
namespace EP273.External42Buckets
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PrefixAssembly
open EP273.External42CoefficientWord
set_option autoImplicit false

abbrev Line := HingeRow

def threshold (q c N : Nat) : Nat := (c-1000)*q/(c*N)+1

def firstLine (q c N w : Nat) : Line :=
  ⟨threshold q c N,ceilDiv (w*c) (16000*q),w*(c-1000)/(16000*N)⟩

def secondLine (q c w : Nat) : Line :=
  ⟨0,ceilDiv (w*c) (16000*q*q),0⟩

def exactLine (q c N w : Nat) : Line :=
  ⟨threshold (q*q) c N,ceilDiv (w*c) (16000*q*q),w*(c-1000)/(16000*N)⟩

def lineValue (r : Line) (h : Nat) : Nat :=
  if r.k≤h then h*r.sl-r.it else 0

theorem threshold_mono_N (q c N : Nat) (hN : 0<N) (hc : 0<c) :
    threshold q c N≤threshold q c 1 := by
  unfold threshold
  rw [Nat.mul_one]
  have hh : c≤c*N := by
    have h:=Nat.mul_le_mul_left c (show 1≤N from by omega)
    simpa using h
  have hd:=Nat.div_le_div_left (a:=(c-1000)*q) hh hc
  omega

theorem actual_thresholds_check : EP273.External42Budget.allRows.all
    (fun r=>decide (threshold r.q r.c 1≤265 ∧ threshold (r.q*r.q) r.c 1≤270263))=true := by decide

theorem actual_coarse_threshold (r : EP273.External42Budget.Row) (N : Nat)
    (hr : r∈EP273.External42Budget.allRows) (hN : 0<N) (hc : 0<r.c) :
    threshold r.q r.c N<300 := by
  have h : threshold r.q r.c 1≤265 ∧ _ :=
    of_decide_eq_true (List.all_eq_true.mp actual_thresholds_check r hr)
  have hm:=threshold_mono_N r.q r.c N hN hc
  omega

theorem exactLine_active (q c N w h : Nat)
    (hq : 0<q) (hc : 0<c) (hN : 0<N)
    (hk : (exactLine q c N w).k≤h) :
    (exactLine q c N w).it≤h*(exactLine q c N w).sl := by
  by_cases hw : w=0
  · simp [hw,exactLine,ceilDiv]
  · have hK : (c-1000)*(q*q)<c*N*h :=
      (threshold_iff _ _ _ (Nat.mul_pos hc hN)).1 hk
    have h0:=Nat.mul_lt_mul_of_pos_left hK (show 0<w*16000 from Nat.mul_pos (by omega) (by decide))
    have hp : (w*(c-1000))*(16000*q*q)<(w*c)*(16000*N)*h := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h0
    have hh:=active_intercept_le (w*c) (w*(c-1000)) (16000*q*q) (16000*N) h
      (Nat.mul_pos (Nat.mul_pos (by decide) hq) hq) hp
    simpa [exactLine,Nat.mul_comm] using hh

theorem firstLine_active (q c N w h : Nat)
    (hq : 0<q) (hc : 0<c) (hN : 0<N)
    (hk : (firstLine q c N w).k≤h) :
    (firstLine q c N w).it≤h*(firstLine q c N w).sl := by
  by_cases hw : w=0
  · simp [hw,firstLine,ceilDiv]
  · have hK : (c-1000)*q<c*N*h :=
      (threshold_iff _ _ _ (Nat.mul_pos hc hN)).1 hk
    have h0:=Nat.mul_lt_mul_of_pos_left hK (show 0<w*16000 from Nat.mul_pos (by omega) (by decide))
    have hp : (w*(c-1000))*(16000*q)<(w*c)*(16000*N)*h := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h0
    have hh:=active_intercept_le (w*c) (w*(c-1000)) (16000*q) (16000*N) h
      (Nat.mul_pos (by decide) hq) hp
    simpa [firstLine,Nat.mul_comm] using hh

theorem firstLine_raw (q c N w h : Nat) :
    lineValue (firstLine q c N w) h=rawCoeff w c (c-1000) q N 16000 1 1 h := by
  unfold lineValue firstLine rawCoeff threshold
  simp [Nat.mul_comm]
theorem exactLine_raw (q c N w h : Nat) :
    lineValue (exactLine q c N w) h=rawCoeff w c (c-1000) (q*q) N 16000 1 1 h := by
  unfold lineValue exactLine rawCoeff threshold
  simp [Nat.mul_assoc,Nat.mul_comm]

structure Charge where
  r : Nat
  row : Line

def charges (q c N w v : Nat) : List Charge :=
  [⟨v*q%15015,firstLine q c N w⟩,⟨v*q*q%15015,secondLine q c w⟩]

def selectResidue (rows : List Charge) (r : Nat) : List Line :=
  (rows.filter (fun z=>decide (z.r=r))).map Charge.row

def exactK (rows : List Line) (f : Line→Nat) (k : Nat) : Nat :=
  wt rows (fun r=>if r.k=k then f r else 0)

def prefixK (rows : List Line) (f : Line→Nat) : Nat→Nat
  | 0=>exactK rows f 0
  | k+1=>prefixK rows f k+exactK rows f (k+1)

/-- Exactly the source Bucket::sum cumulative array. -/
theorem prefixK_exact (rows : List Line) (f : Line→Nat) (k : Nat) :
    prefixK rows f k=wt rows (fun r=>if r.k≤k then f r else 0) := by
  induction k with
  | zero=>simp [prefixK,exactK,Nat.le_zero_eq]
  | succ k ih=>
    rw [prefixK,ih,exactK,←wt_add]
    apply wt_congr
    intro r hr
    by_cases h : r.k≤k
    · have h1 : r.k≤k+1 := by omega
      have h0 : r.k≠k+1 := by omega
      simp [h,h0,h1]
    · by_cases hh : r.k=k+1
      · rw [if_neg h,if_pos hh,if_pos (by omega : r.k≤k+1)]
        simp
      · have h1 : ¬r.k≤k+1 := by omega
        simp [h,hh,h1]

theorem prefixK_activeRows (rows : List Line) (f : Line→Nat) (k : Nat) :
    prefixK rows f k=wt (activeRows rows k) f := by
  rw [prefixK_exact]
  unfold activeRows
  induction rows with
  | nil=>rfl
  | cons r rs ih=>
    by_cases h : r.k≤k <;> simp [wt,h,ih]

def bucketValue (rows : List Charge) (r h : Nat) : Nat :=
  let a:=selectResidue rows r
  h*prefixK a HingeRow.sl (min h 299)-prefixK a HingeRow.it (min h 299)

theorem saturated_prefix (rows : List Line) (f : Line→Nat) (h : Nat)
    (hK : ∀ z∈rows,z.k<300) :
    prefixK rows f (min h 299)=prefixK rows f h := by
  rw [prefixK_exact,prefixK_exact]
  apply wt_congr
  intro z hz
  have hh:=hK z hz
  by_cases he : z.k≤h
  · rw [if_pos he,if_pos (Nat.le_min.mpr ⟨he,by omega⟩)]
  · rw [if_neg he,if_neg (fun h=>he (Nat.le_trans h (Nat.min_le_left _ _)))]

theorem bucketValue_exact (rows : List Charge) (r h : Nat)
    (hK : ∀ z∈selectResidue rows r,z.k<300)
    (hActive : ∀ z∈selectResidue rows r,z.k≤h→z.it≤h*z.sl) :
    bucketValue rows r h=wt (selectResidue rows r) (fun z=>lineValue z h) := by
  unfold bucketValue
  dsimp only
  rw [saturated_prefix _ _ _ hK,saturated_prefix _ _ _ hK,
    prefixK_activeRows,prefixK_activeRows]
  exact groupedHinge_exact _ h hActive

/-- Actual source exact E task selection cut. No label is omitted. -/
def vcut (q : Nat) : Nat := if q≤109 then 1000 else if q≤257 then 89 else 47

def coarseKey (q cell : Nat) (k : PriorKey) : Bool :=
  match k.v with
  | .residue _=>true
  | .exact v=>decide (85000<cell ∧ vcut q<v)

def exactKey (q cell : Nat) (k : PriorKey) : Bool :=
  match k.v with
  | .residue _=>false
  | .exact v=>decide (cell≤85000∨v≤vcut q)

theorem keyPartition (q cell : Nat) (k : PriorKey) :
    coarseKey q cell k= !exactKey q cell k := by
  cases k with
  | mk n v =>
    cases v with
    | residue r=>rfl
    | exact v=>
      unfold coarseKey exactKey
      by_cases h : 85000<cell ∧ vcut q<v
      · have h' : ¬(cell≤85000∨v≤vcut q) := by omega
        simp [h,h']
      · have h' : cell≤85000∨v≤vcut q := by omega
        simp [h,h']

theorem partition_weight (xs : Sparse) (q cell : Nat) (f : PriorKey×Nat→Nat) :
    wt xs f=wt (xs.filter (fun x=>coarseKey q cell x.1)) f+
      wt (xs.filter (fun x=>exactKey q cell x.1)) f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have h:=keyPartition q cell x.1
    cases he : exactKey q cell x.1 <;>
      simp [List.filter_cons,wt,he,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms actual_coarse_threshold
#print axioms exactLine_active
#print axioms firstLine_active
#print axioms prefixK_exact
#print axioms bucketValue_exact
#print axioms keyPartition
#print axioms partition_weight
end EP273.External42Buckets

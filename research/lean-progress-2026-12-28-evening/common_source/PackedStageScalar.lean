import External42PackedBridge

/-! Scalar destination recurrence computed by the packed arithmetic.
Each positive-power output is a sum over the unique wheel source
preimage; E and D preimage sets are the original source-key sets.
The scalar formula is independent of packed word operations. -/
namespace EP273.PackedStageScalar
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.SlotRouting
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageSound
open EP273.PackedStageBudgets
open EP273.PackedStageAuto
open EP273.External42PackedBridge
set_option autoImplicit false

/-- Unique wheel-preimage accumulation, expressed without a native
lookup or unverified inverse index. -/
def preSum (q j i : Nat) (f : Nat→Nat) : Nat :=
  wt (List.range lanes)
    (fun r=>if (unitAt r*q^j)%W=unitAt i then f r else 0)

theorem preSum_single (q j i r : Nat) (f : Nat→Nat) (hi : i<lanes)
    (hr : r<lanes) (hu : Nat.gcd q W=1)
    (hm : (unitAt r*q^j)%W=unitAt i) : preSum q j i f=f r := by
  unfold preSum
  have h : ∀ s∈List.range lanes,
      (if (unitAt s*q^j)%W=unitAt i then f s else 0)=if s=r then f r else 0 := by
    intro s hs
    have hs':=List.mem_range.mp hs
    by_cases he : s=r
    · subst s
      simp [hm]
    · have hh : ¬(unitAt s*q^j)%W=unitAt i := by
        intro h'
        exact he (source_unique (q^j) i s r (Nat.gcd_pow_left_of_gcd_eq_one hu)
          hs' hr h' hm)
      rw [if_neg hh,if_neg he]
  rw [wt_congr _ _ _ h]
  exact wt_one_key _ _ _ List.nodup_range (List.mem_range.mpr hr)

/-- Source mass functions with per-source annulus rounding before
routing. -/
def sD (x : PackedRow) (a i : Nat) : Nat :=
  roundedProduct (digit x.D 128 i) a (2^52)
def sE (x : PackedRow) (a s i : Nat) : Nat :=
  roundedProduct (digit (x.E s) 128 i) a (2^52)

def scalar_D (x : PackedRow) (a q j i : Nat) : Nat :=
  if j=0 then sD x a i else
  preSum q j i (fun r=>
    sD x a r+
    (if 240000<unitAt r*q^j then sE x a 0 r else 0)+
    wt (List.range' 1 15) (fun s=>sE x a s r))

def scalar_E (x : PackedRow) (a q j s i : Nat) : Nat :=
  if j=0 then sE x a s i else
  preSum q j i (fun r=>if unitAt r*q^j≤240000 ∧ slot (unitAt r*q^j)=s
    then sE x a 0 r else 0)

theorem source_round_D (x : PackedRow) (a i : Nat) (hx : SourceOK x)
    (ha : a≤2^52) (hi : i<lanes) :
    digit (rowRound x a).D 128 i=sD x a i :=
  rowRound_D x a i hx.1 hi hx.2.2.1 ha

theorem source_round_E (x : PackedRow) (a s i : Nat) (hx : SourceOK x)
    (ha : a≤2^52) (hs : s<16) (hi : i<lanes) :
    digit ((rowRound x a).E s) 128 i=sE x a s i :=
  rowRound_E x a s i (hx.2.1 s hs) hi (hx.2.2.2 s hs) ha

theorem route_scalar_D (x : PackedRow) (a q j i : Nat)
    (hx : SourceOK x) (ha : a≤2^52) (hi : i<lanes) (hu : Nat.gcd q W=1) :
    digit (route (rowRound x a) q j).D 128 i=scalar_D x a q j i := by
  unfold scalar_D
  by_cases hj : j=0
  · rw [if_pos hj]
    unfold route
    rw [if_pos hj]
    exact source_round_D _ _ _ hx ha hi
  · rw [if_neg hj]
    let y:=rowRound x a
    have hy:=roundOK x a hx ha
    have hb:=source_no_carry y q j (fun s hs=>Nat.le_of_lt (hy.2.2.1 s hs))
      (fun s hs r hr=>Nat.le_of_lt (hy.2.2.2 s hs r hr))
    obtain ⟨r,hr,hm,hd⟩:=route_D_digit y q j i (by omega) hi
      (Nat.gcd_pow_left_of_gcd_eq_one hu) hy.1 hy.2.1 hb
    change digit (route y q j).D 128 i=_
    rw [hd,preSum_single q j i r _ hi hr hu hm]
    unfold y
    rw [source_round_D x a r hx ha hr,source_round_E x a 0 r hx ha (by decide) hr]
    have hh : wt (List.range' 1 15) (fun s=>digit ((rowRound x a).E s) 128 r)=
        wt (List.range' 1 15) (fun s=>sE x a s r) := by
      apply wt_congr
      intro s hs
      exact source_round_E x a s r hx ha (by have hz:=List.mem_range'_1.mp hs; omega) hr
    rw [hh]

theorem route_scalar_E (x : PackedRow) (a q j s i : Nat)
    (hx : SourceOK x) (ha : a≤2^52) (hs : s<16)
    (hi : i<lanes) (hu : Nat.gcd q W=1) :
    digit ((route (rowRound x a) q j).E s) 128 i=scalar_E x a q j s i := by
  unfold scalar_E
  by_cases hj : j=0
  · rw [if_pos hj]
    unfold route
    rw [if_pos hj]
    exact source_round_E _ _ _ _ hx ha hs hi
  · rw [if_neg hj]
    obtain ⟨r,hr,hm,hd⟩:=route_E_digit (rowRound x a) q j s i (by omega) hi
      (Nat.gcd_pow_left_of_gcd_eq_one hu)
    rw [hd,preSum_single q j i r _ hi hr hu hm,
      source_round_E x a 0 r hx ha (by decide) hr]

/-- Complete scalar source recurrence for D/E word outputs. The
predecessor N is exact because N' = N(e+1); every j is retained. -/
def stageScalarD (old : Nat→PackedRow) (q c N i : Nat) : Nat :=
  wt [0,1,2,3] (fun e=>
    if N%(e+1)=0 ∧ N≤2048 then
      wt (List.range (e+1)) (fun j=>scalar_D (old (N/(e+1)))
        (lowerAnnulus q c 1000 (2^52) e) q j i)
    else 0)

def stageScalarE (old : Nat→PackedRow) (q c N s i : Nat) : Nat :=
  wt [0,1,2,3] (fun e=>
    if N%(e+1)=0 ∧ N≤2048 then
      wt (List.range (e+1)) (fun j=>scalar_E (old (N/(e+1)))
        (lowerAnnulus q c 1000 (2^52) e) q j s i)
    else 0)

theorem stage_scalar_D (old : Nat→PackedRow) (q c N i : Nat)
    (hOld : ∀ n,SourceOK (old n)) (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52)
    (hi : i<lanes) :
    digit (stageRow old q c N).D 128 i=stageScalarD old q c N i := by
  have hh:=(stage_auto old q c N hOld hu hA).2.2.1 i hi
  rw [hh]
  unfold stageTerms stageScalarD
  rw [wt_flatMap]
  apply wt_congr
  intro e he
  by_cases h : N%(e+1)=0 ∧ N≤2048
  · rw [if_pos h,if_pos h,wt_map]
    apply wt_congr
    intro j hj
    exact route_scalar_D _ _ _ _ _ (hOld _) (hA e he) hi hu
  · rw [if_neg h,if_neg h]
    rfl

theorem stage_scalar_E (old : Nat→PackedRow) (q c N s i : Nat)
    (hOld : ∀ n,SourceOK (old n)) (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52)
    (hs : s<16) (hi : i<lanes) :
    digit ((stageRow old q c N).E s) 128 i=stageScalarE old q c N s i := by
  have hh:=(stage_auto old q c N hOld hu hA).2.2.2 s hs i hi
  rw [hh]
  unfold stageTerms stageScalarE
  rw [wt_flatMap]
  apply wt_congr
  intro e he
  by_cases h : N%(e+1)=0 ∧ N≤2048
  · rw [if_pos h,if_pos h,wt_map]
    apply wt_congr
    intro j hj
    exact route_scalar_E _ _ _ _ _ _ (hOld _) (hA e he) hs hi hu
  · rw [if_neg h,if_neg h]
    rfl

#print axioms preSum_single
#print axioms route_scalar_D
#print axioms route_scalar_E
#print axioms stage_scalar_D
#print axioms stage_scalar_E
end EP273.PackedStageScalar

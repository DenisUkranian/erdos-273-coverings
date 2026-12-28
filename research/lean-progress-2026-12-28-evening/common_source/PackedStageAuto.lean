import PackedStageWidths

/-! Automatic packed recurrence budget certificate. The scalar
external42 Z-up proof bounds every represented source weight by
3*SP (SP=2^52). Given that actual per-source mass bound, the finite
packed computation has no unverified carry or truncation conditions. -/
namespace EP273.PackedStageAuto
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageSound
open EP273.PackedStageBudgets
open EP273.PackedStageWidths
set_option autoImplicit false

def SourceOK (x : PackedRow) : Prop :=
  (x.D<2^(128*lanes)) ∧
  (∀ s<16,x.E s<2^(128*lanes)) ∧
  (∀ i<lanes,digit x.D 128 i<3*2^52) ∧
  (∀ s<16,∀ i<lanes,digit (x.E s) 128 i<3*2^52)

theorem rounded_le (m a : Nat) (ha : a≤2^52) : m*a/(2^52)≤m := by
  have hh:=Nat.mul_le_mul_left m ha
  exact (Nat.div_le_iff_le_mul (by decide : 0<2^52)).2 (by
    have hpos:=Nat.two_pow_pos 52; omega)

theorem roundOK (x : PackedRow) (a : Nat) (hx : SourceOK x) (ha : a≤2^52) :
    SourceOK (rowRound x a) := by
  refine ⟨rowRound_width_D x a,fun s _=>rowRound_width_E x a s,?_,?_⟩
  · intro i hi
    rw [rowRound_D x a i hx.1 hi hx.2.2.1 ha]
    exact Nat.lt_of_le_of_lt (rounded_le _ _ ha) (hx.2.2.1 i hi)
  · intro s hs i hi
    rw [rowRound_E x a s i (hx.2.1 s hs) hi (hx.2.2.2 s hs) ha]
    exact Nat.lt_of_le_of_lt (rounded_le _ _ ha) (hx.2.2.2 s hs i hi)

theorem routeOK_D_width (x : PackedRow) (q j : Nat) (hx : SourceOK x) :
    (route x q j).D<2^(128*lanes) :=
  route_D_width x q j hx.1 hx.2.1
    (source_no_carry x q j
      (fun i hi=>Nat.le_of_lt (hx.2.2.1 i hi))
      (fun s hs i hi=>Nat.le_of_lt (hx.2.2.2 s hs i hi)))

theorem routeOK_E_width (x : PackedRow) (q j s : Nat) (hx : SourceOK x)
    (hs : s<16) : (route x q j).E s<2^(128*lanes) :=
  route_E_width x q j s hx.2.1 hs

theorem routeOK_D_mass (x : PackedRow) (q j i : Nat) (hx : SourceOK x)
    (hi : i<lanes) (hu : Nat.gcd q W=1) :
    digit (route x q j).D 128 i≤51*2^52 := by
  by_cases hj : j=0
  · unfold route
    rw [if_pos hj]
    have hh:=hx.2.2.1 i hi
    omega
  · have hpow : Nat.gcd (q^j) W=1 := Nat.gcd_pow_left_of_gcd_eq_one hu
    have hB := source_no_carry x q j
      (fun i hi=>Nat.le_of_lt (hx.2.2.1 i hi))
      (fun s hs i hi=>Nat.le_of_lt (hx.2.2.2 s hs i hi))
    obtain ⟨r,hr,hm,hd⟩:=route_D_digit x q j i (by omega) hi hpow hx.1 hx.2.1 hB
    rw [hd]
    have hD:=hx.2.2.1 r hr
    have hE0:=hx.2.2.2 0 (by decide) r hr
    have ht:=wt_length_bound (List.range' 1 15) (fun s=>digit (x.E s) 128 r)
      (3*2^52) (by
        intro s hs
        have hh:=List.mem_range'_1.mp hs
        exact Nat.le_of_lt (hx.2.2.2 s (by omega) r hr))
    simp only [List.length_range'] at ht
    split <;> omega

theorem routeOK_E_mass (x : PackedRow) (q j s i : Nat) (hx : SourceOK x)
    (hs : s<16) (hi : i<lanes) (hu : Nat.gcd q W=1) :
    digit ((route x q j).E s) 128 i≤51*2^52 := by
  by_cases hj : j=0
  · unfold route
    rw [if_pos hj]
    have hh:=hx.2.2.2 s hs i hi
    omega
  · have hpow : Nat.gcd (q^j) W=1 := Nat.gcd_pow_left_of_gcd_eq_one hu
    obtain ⟨r,hr,hm,hd⟩:=route_E_digit x q j s i (by omega) hi hpow
    rw [hd]
    have hh:=hx.2.2.2 0 (by decide) r hr
    split <;> omega

/-- Every term of the destination stage originates in the specified
rounded predecessor and one of the exact e+1 divisor extensions. -/
theorem stageTerm_origin (old : Nat→PackedRow) (q c N : Nat) (x : PackedRow)
    (hx : x∈stageTerms old q c N) :
    ∃ e∈[0,1,2,3],N%(e+1)=0 ∧ N≤2048 ∧
      ∃ j<e+1,x=route (rowRound (old (N/(e+1)))
        (lowerAnnulus q c 1000 (2^52) e)) q j := by
  unfold stageTerms at hx
  obtain ⟨e,he,hm⟩:=List.mem_flatMap.mp hx
  by_cases h : N%(e+1)=0 ∧ N≤2048
  · rw [if_pos h] at hm
    obtain ⟨j,hj,hh⟩:=List.mem_map.mp hm
    exact ⟨e,he,h.1,h.2,j,List.mem_range.mp hj,hh.symm⟩
  · rw [if_neg h] at hm
    simp at hm

/-- Source-level invariant suffices for exact final packed-word width
and lane sum; no per-destination or intermediate bit claim is trusted. -/
theorem stage_auto (old : Nat→PackedRow) (q c N : Nat)
    (hOld : ∀ t,SourceOK (old t)) (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52) :
    (stageRow old q c N).D<2^(128*lanes) ∧
    (∀ s<16,(stageRow old q c N).E s<2^(128*lanes)) ∧
    (∀ i<lanes,digit (stageRow old q c N).D 128 i=
      wt (stageTerms old q c N) (fun x=>digit x.D 128 i)) ∧
    (∀ s<16,∀ i<lanes,digit ((stageRow old q c N).E s) 128 i=
      wt (stageTerms old q c N) (fun x=>digit (x.E s) 128 i)) := by
  have hd (x : PackedRow) (hx : x∈stageTerms old q c N) :
      x.D<2^(128*lanes) ∧ ∀ i<lanes,digit x.D 128 i≤51*2^52 := by
    obtain ⟨e,he,_,_,j,_,rfl⟩:=stageTerm_origin old q c N x hx
    have hOK:=roundOK (old (N/(e+1))) _ (hOld _) (hA e he)
    exact ⟨routeOK_D_width _ q j hOK,fun i hi=>routeOK_D_mass _ q j i hOK hi hu⟩
  have he (x : PackedRow) (hx : x∈stageTerms old q c N) (s : Nat) (hs : s<16) :
      x.E s<2^(128*lanes) ∧ ∀ i<lanes,digit (x.E s) 128 i≤51*2^52 := by
    obtain ⟨e,hm,_,_,j,_,rfl⟩:=stageTerm_origin old q c N x hx
    have hOK:=roundOK (old (N/(e+1))) _ (hOld _) (hA e hm)
    exact ⟨routeOK_E_width _ q j s hOK hs,fun i hi=>routeOK_E_mass _ q j s i hOK hs hi hu⟩
  have bd:=stage_no_carry old q c N PackedRow.D (fun x hx=>(hd x hx).2)
  have be (s : Nat) (hs : s<16) :=
    stage_no_carry old q c N (fun x=>x.E s) (fun x hx=>(he x hx s hs).2)
  refine ⟨?_,?_,fun i hi=>stage_D_digit old q c N i hi (fun x hx=>(hd x hx).1) bd,
    fun s hs i hi=>stage_E_digit old q c N s i hi (fun x hx=>(he x hx s hs).1) (be s hs)⟩
  · rw [stageTerms_eq,sumRow_D_word]
    have hh : wt ((stageTerms old q c N).map PackedRow.D) (fun y=>y)=
        wt (stageTerms old q c N) PackedRow.D := wt_map _ _ id
    rw [←hh]
    apply sum_width _ _ _ (by decide)
    · intro P hP
      obtain ⟨x,hx,hh⟩:=List.mem_map.mp hP
      rw [←hh]
      exact (hd x hx).1
    · intro i hi
      rw [wt_map]
      exact bd i hi
  · intro s hs
    rw [stageTerms_eq,sumRow_E_word]
    have hh : wt ((stageTerms old q c N).map (fun x=>x.E s)) (fun y=>y)=
        wt (stageTerms old q c N) (fun x=>x.E s) := wt_map _ _ id
    rw [←hh]
    apply sum_width _ _ _ (by decide)
    · intro P hP
      obtain ⟨x,hx,hh⟩:=List.mem_map.mp hP
      rw [←hh]
      exact (he x hx s hs).1
    · intro i hi
      rw [wt_map]
      exact be s hs i hi

#print axioms roundOK
#print axioms routeOK_D_mass
#print axioms routeOK_E_mass
#print axioms stageTerm_origin
#print axioms stage_auto
end EP273.PackedStageAuto

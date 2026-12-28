import QuantitativeObligations273
import SmoothBaseDensity273
import LiftedResidual273

/-!
The indexed 13,700-mask source problem is now connected to the concrete
actual survivor measure. The normalized residual family excludes the
ten core labels, so the initial gate is the *literal* rowWord live mask
intersected with the complement of the remaining 7-smooth labels.

The final theorem below requires precisely the indexed quantitative
source bounds (actual lower mass and full loss upper); it consumes the
fully kernel-checked mask normalization and constructs the actual
finite CRT kernel. No source row success flag is a premise by itself.
-/
namespace EP273.Literal
open EP273.Reduction EP273.PrimePowerCoordinates EP273.Sequential EP273.ConditionalHinge
set_option autoImplicit false

theorem smooth_period_dvd (rank cap den : Nat → Nat) (fs : List (Nat×Nat))
    (hf : GoodAxes fs) (m : Nat) (hd : m∣axisProd fs) (hsm : IsSmooth m) :
    m∣prodNat (orderedSmoothDims fs) := by
  let a := ((orderedRough rank fs).reverse.map (fun pe => pe.1^pe.2)).map (Nat.gcd m)
  let b := (orderedSmoothDims fs).map (Nat.gcd m)
  have ha : (frameDims (orderedSmoothDims fs) (orderedSpecs rank cap den fs)).map (Nat.gcd m)=a++b := by
    rw [orderedFrame_dims]
    simp [a,b,orderedSmoothDims,List.map_append]
  have hlen : (orderedSpecs rank cap den fs).length=a.length := by simp [orderedSpecs,a]
  have howner := (canonical_smooth_iff rank cap den fs hf m hd).2 hsm
  rw [ha,hlen,owner_none_append_units] at howner
  have hdiv : m∣prodNat (frameDims (orderedSmoothDims fs) (orderedSpecs rank cap den fs)) := by
    rw [orderedFrame_product]
    exact hd
  have hm := divisor_coord_product m _ (orderedFrame_ok rank cap den fs hf) hdiv
  rw [ha,prodNat_append_local,prodNat_units a howner,Nat.one_mul] at hm
  have hp := prod_dvd_of_divvec b _ (gcd_divvec m (orderedSmoothDims fs))
  rw [←hm] at hp
  exact hp

theorem smooth720 : IsSmooth 720 := by
  intro p hp hd
  apply prime_dvd_smooth_product [(2,4),(3,2),(5,1)] p hp
  · intro pe h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst pe
    all_goals exact ⟨prime_of_bounded _ (by decide) (by decide),by decide⟩
  · exact hd

/-- The literal normalized mask is decoded on the actual smooth CRT
coordinate domain, by a finite complete search in its period. -/
def rowGate (i : Nat) (ds : List Nat) (z : List Nat) : Bool :=
  (List.range (prodNat ds)).any (fun x =>
    decide (coordMap ds x=z) && (rowWord i).testBit (x%720))

theorem rowGate_exact (i : Nat) (ds : List Nat) (n : Nat)
    (hCRT : CoordinateOK ds) (h720 : 720∣prodNat ds) :
    rowGate i ds (coordMap ds n)=(rowWord i).testBit (n%720) := by
  have hpos := coord_prod_pos ds hCRT
  have hb : ((rowWord i).testBit ((n%prodNat ds)%720)) =
      (rowWord i).testBit (n%720) := by rw [Nat.mod_mod_of_dvd n h720]
  cases hbit : (rowWord i).testBit (n%720)
  · unfold rowGate
    cases hg : (List.range (prodNat ds)).any
        (fun x => decide (coordMap ds x=coordMap ds n) && (rowWord i).testBit (x%720))
    · rfl
    · obtain ⟨x,hx,hh⟩ := List.any_eq_true.mp hg
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      have he : x=n%prodNat ds := by
        apply crt_list_unique ds hCRT x (n%prodNat ds)
          (List.mem_range.mp hx) (Nat.mod_lt _ hpos)
        rw [coordMap_period]
        exact hh.1
      rw [he,hb,hbit] at hh
      cases hh.2
  · unfold rowGate
    apply List.any_eq_true.mpr
    refine ⟨n%prodNat ds,List.mem_range.mpr (Nat.mod_lt _ hpos),?_⟩
    rw [coordMap_period,hb,hbit]
    simp

/-- The original masked base is the actual uniform measure on the raw
row's live points surviving all remaining smooth labels. -/
def maskedBase (i : Nat) (xs : List Class) (ds : List Nat) (as : List AxisSpec) : State :=
  let r := familyBase xs ds as
  {xs := r.xs,
    weight := fun z => if rowGate i ds z then r.weight z else 0,
    good := fun z => rowGate i ds z && r.good z}

theorem masked_supported (i : Nat) (xs : List Class) (ds : List Nat) (as : List AxisSpec) :
    (maskedBase i xs ds as).Supported := by
  let r := familyBase xs ds as
  have hr : r.Supported := base_supported (familyLabels xs ds as) as.length ds
  intro z hz hw
  change z∈r.xs at hz
  change 0<(if rowGate i ds z then r.weight z else 0) at hw
  change (rowGate i ds z && r.good z)=true
  cases h : rowGate i ds z
  · simp [h] at hw
  · simp [h] at hw
    simp [h,hr z hz hw]

theorem masked_grid (i : Nat) (xs : List Class) (ds : List Nat) (as : List AxisSpec) :
    GridValid (maskedBase i xs ds as) ds :=
  base_grid (familyLabels xs ds as) as.length ds

theorem masked_localized (i : Nat) (xs : List Class) (ds : List Nat) (as : List AxisSpec)
    (hCRT : CoordinateOK (frameDims ds as))
    (hd : ∀ a∈xs,a.modulus∣prodNat (frameDims ds as)) :
    Localized xs (maskedBase i xs ds as) ds (familyStages xs ds as) := by
  let L := familyLabels xs ds as
  let ss := familyStages xs ds as
  have he : runDims ds ss=frameDims ds as := constructed_dims L as.length ds as
  have hCRT' : CoordinateOK (runDims ds ss) := by rw [he]; exact hCRT
  have hL : L.Correct xs (runDims ds ss) := by rw [he]; exact canonicalLabels_exact _ _ hCRT hd
  have hlocal := constructed_localized L xs ds as hCRT' hL
  intro a ha
  rcases hlocal a ha with h|h
  · left
    intro n hh
    change (rowGate i ds ((coordMap (runDims ds ss) n).drop ss.length) &&
      (familyBase xs ds as).good ((coordMap (runDims ds ss) n).drop ss.length))=true at hh
    simp only [Bool.and_eq_true] at hh
    exact h n hh.2
  · exact Or.inr h

/-- Strong form of literal survivor decoding retaining the exact common
period point, so it can be compared directly with the lifted mask
coverage in normalize_to_lifted_mask_row. -/
theorem actual_survivor_at_decoded (xs : List Class) (r : State)
    (ds : List Nat) (ss : List Stage)
    (hloc : Localized xs r ds ss)
    (x : List Nat) (n : Nat) (he : coordMap (runDims ds ss) n=x)
    (hs : (run r ss).good x=true) :
    ∀ a∈xs,¬Hits a n := by
  intro a ha hh
  rcases hloc a ha with h|h
  · apply h n
    · rw [he]
      exact run_good_base r ss x hs
    · exact hh
  · obtain ⟨pre,s,post,j,hss,hj,hhit⟩ := h
    have hgood : (run r (pre++s::post)).good x=true := by rwa [←hss]
    obtain ⟨y,z,hz,hbad⟩ := run_good_at_stage r pre post s x hgood
    have h2 := hhit n y z (he ▸ hz) hh
    have hb : s.bad z y=true := by
      unfold Stage.bad
      exact List.any_eq_true.mpr ⟨j,hj,by simp [h2.1,h2.2]⟩
    rw [hb] at hbad
    contradiction

def MaskedRatioCertificate (i : Nat) (xs : List Class) (ds : List Nat)
    (as : List AxisSpec) : Prop :=
  ∃ unit a b cost floor : Nat,
    a≤b ∧ b*cost<a*floor ∧
    prodNat ds*floor≤unit*(maskedBase i xs ds as).total ∧
    b*unit*runCharge (maskedBase i xs ds as) (familyStages xs ds as) ≤
      b*cost*(prodNat ds*runScale (maskedBase i xs ds as) (familyStages xs ds as))+
      (b-a)*unit*(runScale (maskedBase i xs ds as) (familyStages xs ds as)*
        (maskedBase i xs ds as).total)

/-- A complete masked quantitative certificate yields a LITERAL surviving
integer INSIDE the original period, on an originally live mask point. -/
theorem masked_numeric_survivor (i : Nat) (xs : List Class) (ds : List Nat)
    (as : List AxisSpec)
    (hCRT : CoordinateOK (frameDims ds as))
    (h720 : 720∣prodNat ds)
    (hd : ∀ a∈xs,a.modulus∣prodNat (frameDims ds as))
    (hcap : ∀ a∈as,a.den≤a.cap ∧ 0<a.den ∧ 0<a.n)
    (cert : MaskedRatioCertificate i xs ds as) :
    ∃ n<prodNat (frameDims ds as),(rowWord i).testBit (n%720)=true ∧
      ∀ a∈xs,¬Hits a n := by
  let L := familyLabels xs ds as
  let r := maskedBase i xs ds as
  let ss := familyStages xs ds as
  have hdim : runDims ds ss=frameDims ds as := constructed_dims L as.length ds as
  have hdims : CoordinateOK (runDims ds ss) := by rw [hdim]; exact hCRT
  have hbaseCRT := frame_base_ok ds as hCRT
  have hs := constructed_stage_specs L as.length as hcap
  have hloc := masked_localized i xs ds as hCRT hd
  obtain ⟨unit,a,b,cost,floor,hab,strict,lower,upper⟩ := cert
  obtain ⟨x,hx,_,hgood⟩ := ratio_actual_survivor r ss (prodNat ds)
    unit a b cost floor (coord_prod_pos ds hbaseCRT)
    (fun s h => (hs s h).2) (masked_supported i xs ds as)
    (fun s h => (hs s h).1) hab strict lower upper
  obtain ⟨n,hn,he⟩ := crt_list (runDims ds ss) x hdims
    (run_grid r ds ss (masked_grid i xs ds as) x hx)
  have havoid := actual_survivor_at_decoded xs r ds ss hloc x n he hgood
  have hb := run_good_base r ss x hgood
  have hlen : ss.length=as.length := makeStages_length L as.length as
  rw [←he,hdim,hlen,base_coords_drop ds as n] at hb
  change (rowGate i ds (coordMap ds n) &&
    (familyBase xs ds as).good (coordMap ds n))=true at hb
  simp only [Bool.and_eq_true] at hb
  have hbit : (rowWord i).testBit (n%720)=true := by
    rw [←rowGate_exact i ds n hbaseCRT h720]
    exact hb.1
  rw [hdim] at hn
  exact ⟨n,hn,hbit,havoid⟩

/-- Precise indexed remaining source obligation. The numerical producer
must prove these actual bounds for every legal residual family (excluding the ten removed core moduli) at its
actual finite CRT period, every literal normalized row, and the chosen
branch cap schedule. This includes all 64 support types; old 42
conditional result tables alone do not prove this proposition. -/
def IndexedMaskedQuantitativeSource : Prop :=
  ∀ (i P : Nat),i<rowCount → 0<P → 360∣P →
    ∀ t : List Class,Legal t → (∀ a∈t,a.modulus∉coreMods) →
      (∀ a∈t,a.modulus∣2*P) →
      ∃ (rank cap den : Nat → Nat),
        (∀ p : Nat,PrimeN p → den p≤cap p ∧ 0<den p) ∧
        ∀ fs : List (Nat×Nat),GoodAxes fs → axisProd fs=2*P →
          MaskedRatioCertificate i t (orderedSmoothDims fs) (orderedSpecs rank cap den fs)

/-- Full original statement reduced to the indexed quantitative source
obligation. The actual mask row normalizer is imported as a checked
theorem, not assumed by this result. -/
theorem original_from_indexed_masks (source : IndexedMaskedQuantitativeSource) :
    ∀ xs : List Class,Legal xs → ¬IntCover xs := by
  intro xs hl hi
  obtain ⟨ys,hyl,P,hP,h360,i,hi0,t,ht,hpool,hmod,hcover⟩ :=
    normalize_to_lifted_mask_row xs hl (int_to_nat_cover xs hi)
  have htail : ∀ a∈t,a.modulus∉coreMods := by
    intro a ha
    have hm : a.modulus∈t.map Class.modulus := List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [hpool] at hm
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      rw [←he]
      exact (oldTail_mem ys 0 b hb).2.1
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      rw [←he]
      exact (oldTail_mem ys 1 b hb).2.1
  obtain ⟨rank,cap,den,hcap,hcert⟩ := source i P hi0 hP h360 t ht htail hmod
  obtain ⟨fs,hf,hprod⟩ := prime_power_factorization (2*P) (by omega)
  have hm : 720∣axisProd fs := by
    rw [hprod]
    obtain ⟨q,hq⟩ := h360
    refine ⟨q,?_⟩
    rw [hq]
    omega
  have h720 := smooth_period_dvd rank cap den fs hf 720 hm smooth720
  have hCRT := orderedFrame_ok rank cap den fs hf
  have hfull := orderedFrame_product rank cap den fs
  rw [hprod] at hfull
  have hdiv : ∀ a∈t,a.modulus∣prodNat
      (frameDims (orderedSmoothDims fs) (orderedSpecs rank cap den fs)) := by
    intro a ha
    rw [hfull]
    exact hmod a ha
  obtain ⟨n,hn,hbit,havoid⟩ := masked_numeric_survivor i t
    (orderedSmoothDims fs) (orderedSpecs rank cap den fs) hCRT h720 hdiv
    (orderedFrame_caps rank cap den fs hf hcap) (hcert fs hf hprod)
  rw [hfull] at hn
  obtain ⟨a,ha,hh⟩ := hcover n hn hbit
  exact havoid a ha hh

end EP273.Literal

#print axioms EP273.Literal.rowGate_exact
#print axioms EP273.Literal.masked_localized
#print axioms EP273.Literal.masked_numeric_survivor
#print axioms EP273.Literal.original_from_indexed_masks

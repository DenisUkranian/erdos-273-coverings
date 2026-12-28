import ConditionalHinge

/-! Integer soundness of the raw (E,D,missing) prefix assembly.
All inequalities are cross-multiplied: no machine integer overflow and
no floating point.  The prior-law checker uses Nat weights at scale S. -/
namespace EP273.PrefixCore
open EP273.ConditionalHinge
set_option autoImplicit false

def ceilDiv (a d : Nat) : Nat := a/d + if a%d=0 then 0 else 1

theorem floor_le (a d : Nat) : d*(a/d)≤a := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self a d

theorem ceil_ge (a d : Nat) (hd : 0<d) : a≤d*ceilDiv a d := by
  have h := Nat.div_add_mod a d
  have hm := Nat.mod_lt a hd
  unfold ceilDiv
  by_cases hz : a%d=0
  · simp [hz]
    omega
  · rw [if_neg hz,Nat.mul_add,Nat.mul_one]
    omega

theorem ceil_formula (a d : Nat) (hd : 0<d) :
    ceilDiv a d = (a+d-1)/d := by
  have h := Nat.div_add_mod a d
  have hm := Nat.mod_lt a hd
  unfold ceilDiv
  by_cases hz : a%d=0
  · simp only [hz,if_true,Nat.add_zero]
    have lo : a/d≤(a+d-1)/d := by
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm]
      omega
    have hi : (a+d-1)/d<a/d+1 := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
      omega
    omega
  · rw [if_neg hz]
    have lo : a/d+1≤(a+d-1)/d := by
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
      omega
    have hi : (a+d-1)/d<a/d+1+1 := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
      omega
    omega

/-- The exact test for activating a linear hinge at integral height h. -/
theorem threshold_iff (a b h : Nat) (ha : 0<a) :
    b/a+1≤h ↔ b<a*h := by
  rw [← Nat.mul_comm h a]
  exact (Nat.div_lt_iff_lt_mul ha)

/-- Outward-rounded slope and intercept for one rational hinge.
The ideal numerator is (a*e*h-b*d)_+ over d*e. -/
def roundedHinge (a b d e h : Nat) : Nat :=
  if b*d<a*e*h then ceilDiv a d*h-b/e else 0

theorem roundedHinge_upper (a b d e h : Nat) (hd : 0<d) :
    a*e*h-b*d ≤ d*e*roundedHinge a b d e h := by
  unfold roundedHinge
  by_cases hp : b*d<a*e*h
  · rw [if_pos hp,Nat.mul_sub]
    have hsl := Nat.mul_le_mul_right (e*h) (ceil_ge a d hd)
    have hit := Nat.mul_le_mul_right d (floor_le b e)
    have hs : a*e*h≤d*e*(ceilDiv a d*h) := by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hsl
    have hi : d*e*(b/e)≤b*d := by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hit
    exact Nat.le_trans (Nat.sub_le_sub_right hs _) (Nat.sub_le_sub_left hi _)
  · rw [if_neg hp,Nat.mul_zero,Nat.sub_eq_zero_of_le (by omega)]
    exact Nat.le_refl 0

/-- The source uses a threshold independent of w, and on a zero weight
atom the source value is still zero.  This theorem validates exactly that
integer threshold/rounding implementation. -/
def rawCoeff (w c delta qpow N den S F h : Nat) : Nat :=
  let k := delta*qpow/(c*N)+1
  if k≤h then ceilDiv (w*c*F) (den*qpow*S)*h -
    (w*delta*F)/(den*N*S) else 0

theorem rawCoeff_upper (w c delta qpow N den S F h : Nat)
    (hc : 0<c) (hN : 0<N) (hq : 0<qpow)
    (hd : 0<den) (hS : 0<S) :
    (w*c*F)*(den*N*S)*h-(w*delta*F)*(den*qpow*S) ≤
      (den*qpow*S)*(den*N*S)*rawCoeff w c delta qpow N den S F h := by
  have hcn : 0<c*N := Nat.mul_pos hc hN
  have hden : 0<den*qpow*S := Nat.mul_pos (Nat.mul_pos hd hq) hS
  by_cases hw : w=0
  · subst w
    simp
  by_cases hF : F=0
  · subst F
    simp
  have hmult : 0<w*F*den*S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd) hS
  have hp : delta*qpow/(c*N)+1≤h ↔
      (w*delta*F)*(den*qpow*S)<(w*c*F)*(den*N*S)*h := by
    rw [threshold_iff _ _ _ hcn]
    have he1 : (w*delta*F)*(den*qpow*S)=
        (w*F*den*S)*(delta*qpow) := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have he2 : (w*c*F)*(den*N*S)*h=
        (w*F*den*S)*(c*N*h) := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [he1,he2]
    exact (Nat.mul_lt_mul_left hmult).symm
  have he : rawCoeff w c delta qpow N den S F h =
      roundedHinge (w*c*F) (w*delta*F) (den*qpow*S) (den*N*S) h := by
    unfold rawCoeff roundedHinge
    by_cases t : delta*qpow/(c*N)+1≤h
    · simp [t,hp.mp t]
    · have tt := fun z => t (hp.mpr z)
      rw [if_neg t,if_neg tt]
  rw [he]
  exact roundedHinge_upper _ _ _ _ _ hden

/-- Jensen for the positive part of a sum: N is exactly the number of
prior divisors. This is the only convexity operation in the E/D step. -/
theorem jensen_divisors {α : Type} (xs : List α) (load : α → Nat)
    (ell : Nat) : xs.length*(wt xs load-ell) ≤
      wt xs (fun x => xs.length*load x-ell) := by
  have helper (n : Nat) :
      wt xs (fun x => n*load x) ≤
        wt xs (fun x => n*load x-ell)+xs.length*ell := by
    induction xs with
    | nil => simp [wt]
    | cons x xs ih =>
      simp only [wt,List.length_cons,Nat.add_mul,Nat.one_mul]
      have hx : n*load x ≤ n*load x-ell+ell := by omega
      omega
  have h := helper xs.length
  rw [wt_mul_left] at h
  rw [Nat.mul_sub]
  omega

/-- Crucial order: remove unrepresented prior divisor contributions
BEFORE applying Jensen with the retained divisor count. Their omitted
total is charged as a first moment, so truncating valuation e to 3
does not justify plugging a smaller N into the full untruncated hinge. -/
theorem truncate_before_jensen {α β : Type} (keep : List α) (lost : List β)
    (a : α→Nat) (b : β→Nat) (ell : Nat) :
    keep.length*(wt keep a+wt lost b-ell) ≤
      wt keep (fun x => keep.length*a x-ell)+keep.length*wt lost b := by
  have hsplit : wt keep a+wt lost b-ell≤wt keep a-ell+wt lost b := by omega
  have h := Nat.mul_le_mul_left keep.length hsplit
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add_right (jensen_divisors keep a ell) _)

/-- Splitting q¹ and q² (as in the D law) can only enlarge the hinge. -/
theorem split_second_power (x y ell : Nat) :
    x+y-ell≤x-ell+y := by omega

/-- Represented rounded masses are submeasures. Any missing exact mass
is charged with a common maximal load. -/
theorem missing_mass_bound {α : Type} (xs : List α)
    (actual lower cost : α → Nat) (Z B : Nat)
    (hLower : ∀ x ∈ xs,lower x≤actual x)
    (hCost : ∀ x ∈ xs,cost x≤B)
    (hTotal : wt xs actual≤Z) :
    wt xs (fun x => actual x*cost x) ≤
      wt xs (fun x => lower x*cost x)+(Z-wt xs lower)*B := by
  have hsplit : wt xs actual =
      wt xs lower+wt xs (fun x => actual x-lower x) := by
    rw [← wt_add]
    apply wt_congr
    intro x hx
    have hh := hLower x hx
    omega
  have hsplitcost : wt xs (fun x => actual x*cost x) =
      wt xs (fun x => lower x*cost x)+
        wt xs (fun x => (actual x-lower x)*cost x) := by
    rw [← wt_add]
    apply wt_congr
    intro x hx
    rw [← Nat.add_mul,Nat.add_sub_of_le (hLower x hx)]
  have hrest : wt xs (fun x => (actual x-lower x)*cost x) ≤
      B*wt xs (fun x => actual x-lower x) := by
    rw [← wt_mul_left]
    apply wt_mono
    intro x hx
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hCost x hx)
  have hremaining : wt xs (fun x => actual x-lower x) ≤ Z-wt xs lower := by omega
  have hbound := Nat.mul_le_mul_left B hremaining
  rw [Nat.mul_comm B (Z-wt xs lower)] at hbound
  omega

/-- One rounded product is a lower atom at the common mass scale. -/
def roundedProduct (w a S : Nat) : Nat := w*a/S

theorem roundedProduct_lower (w a W A S : Nat)
    (hw : w≤W) (ha : a≤A) :
    S*roundedProduct w a S≤W*A := by
  exact Nat.le_trans (floor_le (w*a) S) (Nat.mul_le_mul hw ha)

/-- A bucket can aggregate source masses BEFORE flooring. The result
is a submeasure also when many divisors collide in the same residue. -/
def groupRound {α : Type} (xs : List α) (w : α → Nat) (a S : Nat) : Nat :=
  roundedProduct (wt xs w) a S

theorem groupRound_lower {α : Type} (xs : List α) (w W : α → Nat)
    (a A S : Nat) (ha : a≤A) (hw : ∀ x ∈ xs,w x≤W x) :
    S*groupRound xs w a S ≤ wt xs (fun x => W x*A) := by
  have h := roundedProduct_lower (wt xs w) a (wt xs W) A S (wt_mono xs w W hw) ha
  rw [Nat.mul_comm (wt xs W) A,←wt_mul_left] at h
  exact Nat.le_trans h (Nat.le_of_eq (wt_congr _ _ _ (by intro x hx; exact Nat.mul_comm _ _)))

/-- The E law floors each source atom separately; D floors a grouped
residue bucket. This permits both in a common exact recurrence. -/
theorem sum_rounds_lower {α : Type} (xs : List α) (r ideal : α → Nat)
    (S : Nat) (h : ∀ x ∈ xs,S*r x≤ideal x) :
    S*wt xs r≤wt xs ideal := by
  rw [← wt_mul_left]
  exact wt_mono xs _ _ h

/-- Coarse keys remain consistent when multiplying by a new prime power.
For an overflow atom the exact divisor is intentionally not required. -/
theorem residue_multiply (v r q s W : Nat) (hr : v%W=r%W) :
    (v*q^s)%W=(r*q^s)%W := by
  rw [Nat.mul_mod v (q^s) W,Nat.mul_mod r (q^s) W,hr]

/-- Exact and projected prior keys. Overflow is permanent. -/
inductive DivKey where
  | exact (v : Nat)
  | residue (r : Nat)
deriving DecidableEq, Repr

def keyRep (W : Nat) (k : DivKey) (actual : Nat) : Prop :=
  match k with
  | .exact v => actual=v
  | .residue r => actual%W=r

def advanceKey (W cut q j : Nat) (k : DivKey) : DivKey :=
  match k with
  | .exact v => if v*q^j≤cut then .exact (v*q^j) else .residue ((v*q^j)%W)
  | .residue r => .residue ((r*q^j)%W)

theorem advanceKey_sound (W cut q j actual : Nat) (k : DivKey)
    (h : keyRep W k actual) :
    keyRep W (advanceKey W cut q j k) (actual*q^j) := by
  cases k with
  | exact v =>
    simp [keyRep] at h
    subst actual
    by_cases hh : v*q^j≤cut <;> simp [advanceKey,keyRep,hh]
  | residue r =>
    simp only [keyRep,advanceKey] at *
    have hr : r%W=r := by rw [← h,Nat.mod_mod]
    rw [Nat.mul_mod actual (q^j) W,h,Nat.mul_mod r (q^j) W,hr]

/-- The projected key's N-coordinate is exact. In the valuation atom
e a new p-adic factor has e+1 distinct powers. -/
structure PriorKey where
  N : Nat
  v : DivKey
deriving DecidableEq, Repr

def nextKey (W cut q e j : Nat) (k : PriorKey) : PriorKey :=
  ⟨k.N*(e+1),advanceKey W cut q j k.v⟩

def nextKeyRep (W : Nat) (k : PriorKey) (N actual : Nat) : Prop :=
  k.N=N ∧ keyRep W k.v actual

theorem nextKey_sound (W cut q e j N actual : Nat) (k : PriorKey)
    (h : nextKeyRep W k N actual) :
    nextKeyRep W (nextKey W cut q e j k) (N*(e+1)) (actual*q^j) := by
  exact ⟨congrArg (fun n => n*(e+1)) h.1,advanceKey_sound W cut q j actual k.v h.2⟩

/-- Lower mass for an arbitrary bucket of the exact transition ledger;
dropped states/thresholds simply have reported mass zero. -/
structure StepRow where
  dest : PriorKey
  sourceWeight : Nat
  atomWeight : Nat
deriving Repr

def stepBucket (rows : List StepRow) (k : PriorKey) (S : Nat) : Nat :=
  wt rows (fun x => if x.dest=k then roundedProduct x.sourceWeight x.atomWeight S else 0)

def exactBucket (rows : List StepRow) (k : PriorKey) : Nat :=
  wt rows (fun x => if x.dest=k then x.sourceWeight*x.atomWeight else 0)

theorem stepBucket_sound (rows : List StepRow) (k : PriorKey) (S : Nat) :
    S*stepBucket rows k S≤exactBucket rows k := by
  apply sum_rounds_lower
  intro x hx
  by_cases h : x.dest=k
  · simp only [h,if_true]
    exact roundedProduct_lower _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
  · simp [h]

/-- A certificate is checked against direct exact aggregation. Its
soundness proves a lower bucket without trusting a supplied total. -/
def checkBucket (rows : List StepRow) (k : PriorKey) (S reported : Nat) : Bool :=
  decide (reported≤stepBucket rows k S)

theorem checkBucket_sound (rows : List StepRow) (k : PriorKey) (S reported : Nat)
    (h : checkBucket rows k S reported=true) :
    S*reported≤exactBucket rows k := by
  have hr : reported≤stepBucket rows k S := of_decide_eq_true h
  exact Nat.le_trans (Nat.mul_le_mul_left _ hr) (stepBucket_sound rows k S)

/-- A rounded slope/intercept term is nonnegative whenever the exact
rational hinge is active. This matters when aggregating integer
intercepts: the sum must not convert individual positive parts into
one spurious cancellation. -/
theorem active_intercept_le (a b d e h : Nat) (hd : 0<d)
    (ha : b*d<a*e*h) : b/e≤ceilDiv a d*h := by
  have hh := roundedHinge_upper a b d e h hd
  unfold roundedHinge at hh
  rw [if_pos ha] at hh
  by_cases hc : b/e≤ceilDiv a d*h
  · exact hc
  · have hzero : ceilDiv a d*h-b/e=0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hzero,Nat.mul_zero] at hh
    omega

structure HingeRow where
  k : Nat
  sl : Nat
  it : Nat
deriving Repr

def activeRows (rows : List HingeRow) (h : Nat) : List HingeRow :=
  rows.filter (fun r => decide (r.k≤h))

def groupedHinge (rows : List HingeRow) (h : Nat) : Nat :=
  h*wt (activeRows rows h) HingeRow.sl-wt (activeRows rows h) HingeRow.it

theorem subtract_sum_eq {α : Type} (xs : List α) (a b : α→Nat)
    (hle : ∀ x∈xs,b x≤a x) :
    wt xs a-wt xs b=wt xs (fun x => a x-b x) := by
  have he : wt xs a=wt xs b+wt xs (fun x => a x-b x) := by
    rw [←wt_add]
    apply wt_congr
    intro x hx
    have hh := hle x hx
    omega
  omega

/-- Exact cumulative threshold assembly. This validates the A/B
prefix sums used by D when evaluating a count h; the hypotheses hold
by the outward-rounded active rational inequality above. -/
theorem groupedHinge_exact (rows : List HingeRow) (h : Nat)
    (hactive : ∀ r∈rows,r.k≤h → r.it≤h*r.sl) :
    groupedHinge rows h =
      wt rows (fun r => if r.k≤h then h*r.sl-r.it else 0) := by
  unfold groupedHinge
  rw [←wt_mul_left,subtract_sum_eq]
  · induction rows with
    | nil => rfl
    | cons r rows ih =>
      have hrest : ∀ r∈rows,r.k≤h → r.it≤h*r.sl :=
        fun r hr hk => hactive r (by simp [hr]) hk
      by_cases hk : r.k≤h
      · simp only [activeRows,List.filter_cons,hk,decide_true,if_true,wt] at *
        rw [ih hrest]
      · simp only [activeRows,List.filter_cons,hk,decide_false,Bool.false_eq_true,if_false,wt,Nat.zero_add] at *
        rw [ih hrest]
  · intro r hr
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hr
    exact hactive r hm (of_decide_eq_true hk)

/-- D's q² first moment can aggregate all prior N atoms before
rounding its single linear coefficient. -/
theorem grouped_linear_upper {α : Type} (xs : List α)
    (w : α→Nat) (c F d h : Nat) (hd : 0<d) :
    h*wt xs (fun x => w x*c*F) ≤ d*(h*ceilDiv (wt xs w*c*F) d) := by
  have hw : wt xs (fun x => w x*c*F)=wt xs w*c*F := by
    calc
      _ = wt xs (fun x => F*(c*w x)) := by
        apply wt_congr
        intro x hx
        simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ = _ := by rw [wt_mul_left,wt_mul_left]; simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [hw]
  have hh := Nat.mul_le_mul_left h (ceil_ge (wt xs w*c*F) d hd)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

example : ceilDiv 112 11 = 11 := by decide
example : rawCoeff 100 1250 250 31 2 1000 16 4096 20 = 17460 := by decide
example : checkBucket [⟨⟨2,.exact 31⟩,16,9⟩,⟨⟨2,.exact 31⟩,7,8⟩]
    ⟨2,.exact 31⟩ 16 12 = true := by decide

#print axioms truncate_before_jensen
#print axioms groupedHinge_exact
#print axioms grouped_linear_upper
#print axioms roundedHinge_upper
#print axioms rawCoeff_upper
#print axioms jensen_divisors
#print axioms missing_mass_bound
#print axioms groupRound_lower
#print axioms nextKey_sound
#print axioms checkBucket_sound

end EP273.PrefixCore

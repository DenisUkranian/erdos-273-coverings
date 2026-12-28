import Std

/-! Reusable exact, finite conditional-distortion lemmas for EP273.
All probabilities may be multiplied by a common positive denominator.
Consequently the analytic core is expressed over Nat, not floating point
or any unverified computational oracle.  The list models a finite atomic
space; repeated points merely represent repeated atoms. -/

namespace EP273.ConditionalHinge
set_option autoImplicit false

def wt {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::rest => f x + wt rest f

theorem wt_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : wt xs f = wt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wt]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem wt_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : wt xs f ≤ wt xs g := by
  induction xs with
  | nil => simp [wt]
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem wt_zero {α : Type} (xs : List α) :
    wt xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wt,ih]

theorem wt_add {α : Type} (xs : List α) (f g : α → Nat) :
    wt xs (fun x => f x + g x) = wt xs f + wt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wt, ih]
    omega

theorem wt_mul_left {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    wt xs (fun x => a * f x) = a * wt xs f := by
  induction xs with
  | nil => simp [wt]
  | cons x xs ih => simp only [wt, ih, Nat.mul_add]

def mass {α : Type} (xs : List α) (μ : α → Nat) (P : α → Bool) : Nat :=
  wt xs (fun x => if P x then μ x else 0)

theorem mass_le_total {α : Type} (xs : List α) (μ : α → Nat) (P : α → Bool) :
    mass xs μ P ≤ wt xs μ := by
  apply wt_mono
  intro x _
  cases h : P x <;> simp [h]

theorem mass_inter_left {α : Type} (xs : List α) (μ : α → Nat) (P Q : α → Bool) :
    mass xs μ (fun x => P x && Q x) ≤ mass xs μ P := by
  apply wt_mono
  intro x _
  cases hP : P x <;> cases hQ : Q x <;> simp [hP,hQ]

theorem mass_inter_right {α : Type} (xs : List α) (μ : α → Nat) (P Q : α → Bool) :
    mass xs μ (fun x => P x && Q x) ≤ mass xs μ Q := by
  apply wt_mono
  intro x _
  cases hP : P x <;> cases hQ : Q x <;> simp [hP,hQ]

theorem mass_union {α : Type} (xs : List α) (μ : α → Nat) (P Q : α → Bool) :
    mass xs μ (fun x => P x || Q x) ≤ mass xs μ P + mass xs μ Q := by
  unfold mass
  rw [← wt_add]
  apply wt_mono
  intro x _
  cases hP : P x <;> cases hQ : Q x <;> simp [hP,hQ]

def load {ι α : Type} (js : List ι) (w : ι → Nat)
    (E : ι → α → Bool) (x : α) : Nat :=
  wt js (fun j => if E j x then w j else 0)

def hingeMass {α : Type} (xs : List α) (μ L : α → Nat) (ell : Nat) : Nat :=
  wt xs (fun x => μ x * (L x - ell))

/-- Exact finite Fubini for a load of weighted indicators, restricted to an
arbitrary gate. This requires no independence of the indicators. -/
theorem gate_load {ι α : Type} (xs : List α) (js : List ι)
    (μ : α → Nat) (w : ι → Nat) (E : ι → α → Bool) (P : α → Bool) :
    wt xs (fun x => if P x then μ x * load js w E x else 0) =
      wt js (fun j => w j * mass xs μ (fun x => P x && E j x)) := by
  induction js with
  | nil => simp [load,wt,wt_zero]
  | cons j js ih =>
    simp only [wt]
    calc
      wt xs (fun x => if P x then μ x * load (j::js) w E x else 0) =
          wt xs (fun x => (if P x && E j x then w j * μ x else 0) +
            (if P x then μ x * load js w E x else 0)) := by
        apply wt_congr
        intro x _
        cases hP : P x <;> cases hE : E j x <;>
          simp [load,wt,hP,hE,Nat.mul_add,Nat.mul_comm]
      _ = w j * mass xs μ (fun x => P x && E j x) +
            wt xs (fun x => if P x then μ x * load js w E x else 0) := by
        rw [wt_add]
        congr 1
        unfold mass
        rw [← wt_mul_left]
        apply wt_congr
        intro x _
        cases h : P x && E j x <;> simp [h]
      _ = _ := by rw [ih]

/-- Positive-part support identity, valid for arbitrary finite atomic weights. -/
theorem hinge_support {α : Type} (xs : List α) (μ L : α → Nat) (ell : Nat) :
    hingeMass xs μ L ell +
      ell * mass xs μ (fun x => decide (ell < L x)) =
      wt xs (fun x => if ell < L x then μ x * L x else 0) := by
  unfold hingeMass mass
  rw [← wt_mul_left, ← wt_add]
  apply wt_congr
  intro x _
  by_cases h : ell < L x
  · simp only [h, decide_true, if_true]
    rw [Nat.mul_comm ell (μ x), ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  · have hh : L x - ell = 0 := by omega
    simp [h, hh]

/-- Every gated load is bounded by the positive part plus the gated
threshold, even if the gate is unrelated to the load. -/
theorem gate_hinge_bound {α : Type} (xs : List α) (μ L : α → Nat)
    (ell : Nat) (P : α → Bool) :
    wt xs (fun x => if P x then μ x * L x else 0) ≤
      hingeMass xs μ L ell + ell * mass xs μ P := by
  unfold hingeMass mass
  rw [← wt_mul_left, ← wt_add]
  apply wt_mono
  intro x _
  cases hP : P x
  · simp [hP]
  · simp only [hP,if_true]
    rw [Nat.mul_comm ell (μ x), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

/-- The finite rearrangement inequality: a family of indicators with
individual mass caps is dominated for every positive-part load by a
nested family realizing the caps. The nested witness need only supply
prefix gates, not an ordering on the original sample space. -/
theorem nested_domination {ι α β : Type} (xs : List α) (ys : List β)
    (js : List ι) (μ : α → Nat) (ν : β → Nat) (w u : ι → Nat)
    (E : ι → α → Bool) (F : ι → β → Bool) (ell : Nat)
    (hcap : ∀ j ∈ js, mass xs μ (E j) ≤ u j)
    (hprefix : ∀ t ≤ wt xs μ, ∃ P : β → Bool,
       mass ys ν P = t ∧
       ∀ j ∈ js, mass ys ν (fun y => P y && F j y) = min t (u j)) :
    hingeMass xs μ (load js w E) ell ≤
      hingeMass ys ν (load js w F) ell := by
  let P : α → Bool := fun x => decide (ell < load js w E x)
  let t := mass xs μ P
  have ht : t ≤ wt xs μ := mass_le_total xs μ P
  obtain ⟨Q, hQ, hnest⟩ := hprefix t ht
  have ha : hingeMass xs μ (load js w E) ell + ell*t =
      wt js (fun j => w j * mass xs μ (fun x => P x && E j x)) := by
    calc
      _ = wt xs (fun x => if P x then μ x * load js w E x else 0) := by
        simpa only [P,t, decide_eq_true_eq] using hinge_support xs μ (load js w E) ell
      _ = _ := gate_load xs js μ w E P
  have hb : wt js (fun j => w j * mass xs μ (fun x => P x && E j x)) ≤
      wt js (fun j => w j * mass ys ν (fun y => Q y && F j y)) := by
    apply wt_mono
    intro j hj
    rw [hnest j hj]
    apply Nat.mul_le_mul_left
    exact Nat.le_min.mpr ⟨mass_inter_left xs μ P (E j),
      Nat.le_trans (mass_inter_right xs μ P (E j)) (hcap j hj)⟩
  have hc : wt js (fun j => w j * mass ys ν (fun y => Q y && F j y)) ≤
      hingeMass ys ν (load js w F) ell + ell*t := by
    rw [← gate_load ys js ν w F Q, ← hQ]
    exact gate_hinge_bound ys ν (load js w F) ell Q
  omega

/-- Integer grid of n equally weighted atoms, in reverse order. -/
def grid : Nat → List Nat
  | 0 => []
  | n+1 => n :: grid n

theorem grid_prefix (n t : Nat) :
    mass (grid n) (fun _ => 1) (fun x => decide (x<t)) = min n t := by
  induction n with
  | zero => simp [grid,mass,wt]
  | succ n ih =>
    unfold mass at *
    simp only [grid,wt,ih]
    by_cases h : n<t
    · have hn : n≤t := by omega
      have hn1 : n+1≤t := by omega
      simp [h,Nat.min_eq_left hn,Nat.min_eq_left hn1]
      omega
    · have ht : t≤n := by omega
      have ht1 : t≤n+1 := by omega
      simp [h,Nat.min_eq_right ht,Nat.min_eq_right ht1]

/-- Nested grid intersections attain min(t,u) exactly. -/
theorem grid_inter (n t u : Nat) (ht : t≤n) :
    mass (grid n) (fun _ => 1) (fun x => decide (x<t) && decide (x<u)) = min t u := by
  have h : mass (grid n) (fun _ => 1) (fun x => decide (x<t) && decide (x<u)) =
      mass (grid n) (fun _ => 1) (fun x => decide (x < min t u)) := by
    apply wt_congr
    intro x _
    by_cases h1 : x<t <;> by_cases h2 : x<u <;>
      simp [h1,h2,Nat.lt_min]
  rw [h,grid_prefix]
  exact Nat.min_eq_right (Nat.le_trans (Nat.min_le_left _ _) ht)

/-- Concrete alignment theorem: use the integer grid of total mass n.
Real rational masses can be put over their common denominator, so arbitrary
rational caps have this exact finite realization. -/
theorem align_hinge {ι α : Type} (xs : List α) (js : List ι)
    (μ : α → Nat) (w u : ι → Nat) (E : ι → α → Bool) (ell n : Nat)
    (htotal : wt xs μ ≤ n)
    (hcap : ∀ j ∈ js, mass xs μ (E j) ≤ u j) :
    hingeMass xs μ (load js w E) ell ≤
      hingeMass (grid n) (fun _ => 1)
        (load js w (fun j x => decide (x < u j))) ell := by
  apply nested_domination xs (grid n) js μ (fun _ => 1) w u E
    (fun j x => decide (x<u j)) ell hcap
  intro t ht
  have htn : t≤n := Nat.le_trans ht htotal
  refine ⟨fun x => decide (x<t), ?_, ?_⟩
  · rw [grid_prefix,Nat.min_eq_right htn]
  · intro j _
    exact grid_inter n t (u j) htn

/-- Numerator of the maximal retained mass on a uniform n-point axis.
The cap is c/d (with d positive), and bad counts the union of deleted points.
The common denominator is d*n. -/
def retained (c d n bad : Nat) : Nat := min (d*n) (c*(n-bad))

/-- The exact hinge loss, including the case where every point is deleted. -/
theorem retained_loss (c d n bad : Nat) (hc : d≤c) (hb : bad≤n) :
    d*n - retained c d n bad = c*bad - (c-d)*n := by
  unfold retained
  have e1 : c*(n-bad) + c*bad = c*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hb]
  have e2 : (c-d)*n + d*n = c*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hc]
  by_cases h : d*n ≤ c*(n-bad)
  · rw [Nat.min_eq_left h]
    omega
  · have hh : c*(n-bad) ≤ d*n := by omega
    rw [Nat.min_eq_right hh]
    omega

/-- Positive conditional mass and cap are represented by assigning each good
point retained/(d*n*g), where g=n-bad>0.  The inequalities below certify both
normalization and density cap without division. -/
theorem retained_kernel (c d n bad : Nat) :
    retained c d n bad ≤ d*n ∧
    retained c d n bad ≤ c*(n-bad) := by
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- A union-load bound may overcount deleted points; the positive-part loss
is monotone in this larger count. -/
theorem retained_loss_le (c d n bad A : Nat)
    (hc : d≤c) (hb : bad≤n) (hA : bad≤A) :
    d*n - retained c d n bad ≤ c*A - (c-d)*n := by
  rw [retained_loss c d n bad hc hb]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left c hA) _

/-- Product retention is at least one minus the two losses. No statistical
independence of the deleted events is required beyond the product of the
two deliberately chosen conditional kernels. -/
theorem product_loss (D E U V : Nat) (hU : U≤D) (hV : V≤E) :
    D*E ≤ U*V + (D-U)*E + D*(E-V) := by
  have eD : U+(D-U)=D := Nat.add_sub_of_le hU
  have eE : V+(E-V)=E := Nat.add_sub_of_le hV
  have e1 : D*E = U*V+(D-U)*V+U*(E-V)+(D-U)*(E-V) := by
    calc
      D*E = (U+(D-U))*(V+(E-V)) := by rw [eD,eE]
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add]; omega
  have e2 : (D-U)*E = (D-U)*V+(D-U)*(E-V) := by
    rw [← Nat.mul_add,eE]
  have e3 : D*(E-V) = U*(E-V)+(D-U)*(E-V) := by
    rw [← Nat.add_mul,eD]
  omega

/-- Threshold charge on a subset R of W: the pointwise level s is paid only
on R, while the nonnegative overflow may be paid on the larger gate W. -/
theorem threshold_on_subset {α : Type} (xs : List α) (μ L : α → Nat)
    (s : Nat) (R W : α → Bool) (hRW : ∀ x ∈ xs, R x=true → W x=true) :
    wt xs (fun x => if R x then μ x * L x else 0) ≤
      s * mass xs μ R + wt xs (fun x => if W x then μ x * (L x-s) else 0) := by
  unfold mass
  rw [← wt_mul_left, ← wt_add]
  apply wt_mono
  intro x hx
  cases hR : R x
  · simp [hR]
  · have hW := hRW x hx hR
    simp only [hR,hW,if_true]
    rw [Nat.mul_comm s (μ x), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Counting a constant weight over a gate is exact. -/
theorem mass_const {α : Type} (xs : List α) (P : α → Bool) (a : Nat) :
    mass xs (fun _ => a) P = a * mass xs (fun _ => 1) P := by
  unfold mass
  rw [← wt_mul_left]
  apply wt_congr
  intro x _
  cases h : P x <;> simp [h]

theorem mass_partition {α : Type} (xs : List α) (μ : α → Nat) (P : α → Bool) :
    mass xs μ P + mass xs μ (fun x => !P x) = wt xs μ := by
  unfold mass
  rw [← wt_add]
  apply wt_congr
  intro x _
  cases h : P x <;> simp [h]

/-- This is a concrete subprobability kernel, not merely a bound on its
mass. Each allowed point receives the same numerator; the denominator
uses max 1 g so an empty allowed set is handled without division by zero. -/
def kernelWeight {α : Type} (xs : List α) (c d : Nat) (bad : α → Bool)
    (x : α) : Nat :=
  if bad x then 0 else retained c d (wt xs (fun _ => 1))
    (mass xs (fun _ => 1) bad)

def kernelDen {α : Type} (xs : List α) (d : Nat) (bad : α → Bool) : Nat :=
  d * wt xs (fun _ => 1) * max 1 (mass xs (fun _ => 1) (fun x => !bad x))

theorem kernel_support {α : Type} (xs : List α) (c d : Nat) (bad : α → Bool)
    (x : α) (h : bad x=true) :
    kernelWeight xs c d bad x = 0 := by simp [kernelWeight,h]

/-- Every cylinder/event is bounded by its uniform count times the
density cap; the factor d*n cancels against the concrete denominator.
This is stronger than a bound only for the particular deleted union. -/
theorem kernel_event_cap {α : Type} (xs : List α) (c d : Nat)
    (bad P : α → Bool) :
    mass xs (kernelWeight xs c d bad) P ≤
      (c * mass xs (fun _ => 1) (fun x => !bad x)) *
        mass xs (fun _ => 1) P := by
  let n := wt xs (fun _ => 1)
  let b := mass xs (fun _ => 1) bad
  let g := mass xs (fun _ => 1) (fun x => !bad x)
  have hbg : b+g=n := mass_partition xs (fun _ => 1) bad
  have hg : n-b=g := by omega
  have hcap : retained c d n b ≤ c*g := by
    rw [← hg]
    exact (retained_kernel c d n b).2
  change mass xs (kernelWeight xs c d bad) P ≤ (c*g)*mass xs (fun _ => 1) P
  rw [← mass_const]
  apply wt_mono
  intro x _
  cases hP : P x
  · simp [hP]
  · simp only [hP, if_true]
    unfold kernelWeight
    change (if bad x then 0 else retained c d n b) ≤ c*g
    cases h : bad x <;> simp [h,hcap]

theorem kernel_total {α : Type} (xs : List α) (c d : Nat) (bad : α → Bool) :
    wt xs (kernelWeight xs c d bad) =
      retained c d (wt xs (fun _ => 1)) (mass xs (fun _ => 1) bad) *
        mass xs (fun _ => 1) (fun x => !bad x) := by
  let z := retained c d (wt xs (fun _ => 1)) (mass xs (fun _ => 1) bad)
  change wt xs (kernelWeight xs c d bad) = z * mass xs (fun _ => 1) (fun x => !bad x)
  rw [← mass_const]
  apply wt_congr
  intro x _
  cases h : bad x <;> simp [kernelWeight,h,z]

theorem kernel_subprobability {α : Type} (xs : List α) (c d : Nat)
    (bad : α → Bool) : wt xs (kernelWeight xs c d bad) ≤ kernelDen xs d bad := by
  rw [kernel_total]
  unfold kernelDen
  apply Nat.mul_le_mul
  · exact (retained_kernel c d (wt xs (fun _ => 1))
      (mass xs (fun _ => 1) bad)).1
  · exact Nat.le_max_right _ _

/-- Cross-multiplication proves the total retained fraction is
retained/(d*n), including an empty good set. -/
theorem kernel_retained_exact {α : Type} (xs : List α) (c d : Nat)
    (bad : α → Bool) :
    wt xs (kernelWeight xs c d bad) * (d * wt xs (fun _ => 1)) =
      retained c d (wt xs (fun _ => 1)) (mass xs (fun _ => 1) bad) *
        kernelDen xs d bad := by
  let n := wt xs (fun _ => 1)
  let b := mass xs (fun _ => 1) bad
  let g := mass xs (fun _ => 1) (fun x => !bad x)
  have hbg : b+g=n := mass_partition xs (fun _ => 1) bad
  rw [kernel_total]
  unfold kernelDen
  change (retained c d n b*g)*(d*n) = retained c d n b*(d*n*max 1 g)
  by_cases hg : g=0
  · have hb : b=n := by omega
    simp [hg,hb,retained]
  · have h1 : 1≤g := by omega
    rw [Nat.max_eq_right h1]
    ac_rfl

/-- The product retention estimate integrates over the actual smooth
survivor R, while each nonnegative anchor overflow can be extended to W.
D,E are the fixed denominators of the two conditional retained fractions.
L1,L2 are their upper deficit numerators at the corresponding scales. -/
theorem integrated_product_loss {α : Type} (xs : List α) (μ : α → Nat)
    (R W : α → Bool) (D E : Nat) (U V L1 L2 : α → Nat)
    (hRW : ∀ x ∈ xs, R x=true → W x=true)
    (hU : ∀ x ∈ xs, U x≤D) (hV : ∀ x ∈ xs, V x≤E)
    (h1 : ∀ x ∈ xs, D-U x≤L1 x)
    (h2 : ∀ x ∈ xs, E-V x≤L2 x) :
    (D*E)*mass xs μ R ≤
      wt xs (fun x => if R x then μ x*U x*V x else 0) +
      E*wt xs (fun x => if W x then μ x*L1 x else 0) +
      D*wt xs (fun x => if W x then μ x*L2 x else 0) := by
  unfold mass
  rw [← wt_mul_left, ← wt_mul_left, ← wt_mul_left, ← wt_add, ← wt_add]
  apply wt_mono
  intro x hx
  cases hR : R x
  · simp [hR]
  · have hW := hRW x hx hR
    simp only [hR,hW,if_true]
    have h := product_loss D E (U x) (V x) (hU x hx) (hV x hx)
    have hh : D*E ≤ U x*V x+E*L1 x+D*L2 x := by
      calc
        D*E ≤ U x*V x+(D-U x)*E+D*(E-V x) := h
        _ ≤ U x*V x+E*L1 x+D*L2 x := by
          apply Nat.add_le_add
          · apply Nat.add_le_add_left
            rw [Nat.mul_comm (D-U x) E]
            exact Nat.mul_le_mul_left E (h1 x hx)
          · exact Nat.mul_le_mul_left D (h2 x hx)
    have hm := Nat.mul_le_mul_left (μ x) hh
    simp only [Nat.mul_add] at hm
    calc
      (D*E)*μ x = μ x*(D*E) := Nat.mul_comm _ _
      _ ≤ μ x*(U x*V x)+μ x*(E*L1 x)+μ x*(D*L2 x) := hm
      _ = _ := by ac_rfl

/-- General two-cap endgame, with independently certified stage losses.
The caps are c1/d1 and c2/d2, and the mixed threshold is a/b.
After clearing denominators, the residual coefficient is
b*d1*d2-a*c1*c2.  This theorem accommodates symmetric and asymmetric caps,
so the same analytic proof can be reused for different anchor pairs. -/
theorem terminal_two_caps (c1 d1 c2 d2 a b M R S P Q X T H : Nat)
    (hscale : a*c1*c2 ≤ b*d1*d2)
    (hAnchor : (b*d1*d2)*M ≤ (b*d1*d2)*R + (b*c1*d2)*P + (b*c2*d1)*Q)
    (hRest : (b*d1*d2)*R ≤ (b*d1*d2)*S + (a*c1*c2)*M +
        (b*c1*c2)*X + (b*c1*c2)*T + (b*d1*d2)*H)
    (strict : (b*c1*d2)*P + (b*c2*d1)*Q + (b*c1*c2)*X +
      (b*c1*c2)*T + (b*d1*d2)*H < (b*d1*d2-a*c1*c2)*M) :
    0<S := by
  have h : (b*d1*d2-a*c1*c2)*M + (a*c1*c2)*M = (b*d1*d2)*M := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hscale]
  by_cases hS : S=0
  · simp [hS] at hRest
    omega
  · omega

/-- With asymmetric caps 5/3 and 3/2 and threshold 1/100 the cleared
coefficients are 117, 200,180,300,300,120 (scale 120). -/
theorem asymmetric_terminal (M R S P Q X T H : Nat)
    (hAnchor : 120*M ≤ 120*R+200*P+180*Q)
    (hRest : 120*R ≤ 120*S+3*M+300*X+300*T+120*H)
    (strict : 200*P+180*Q+300*X+300*T+120*H < 117*M) :
    0<S := by omega

/-- Terminal certificate for c=5/3 and mixed threshold 1/100.
All quantities in common density units. P,Q are positive-part anchor
charges at threshold 2/5, D is mixed overflow at 1/100, T omitted uniform
low-label mass, H subsequent rough loss. The coefficients are exact:
36*(5/3)=60, 36*(25/9)=100, 36*(25/9)*(1/100)=1.
This lemma does not assert numerical upper bounds; these are separate
hypotheses derived from the covering family and certified coefficients. -/
theorem c53_terminal (M S P Q D T H : Nat)
    (h : 35*M ≤ 36*S + 60*P+60*Q+100*D+100*T+36*H)
    (strict : 60*P+60*Q+100*D+100*T+36*H < 35*M) :
    0<S := by omega

/-- Telescoping finite survivor charges, stated without subtractive
rounding. Each stage has a nonnegative loss upper bound. -/
theorem telescope (start finish : Nat) (losses : List Nat)
    (h : start ≤ finish + losses.sum) (strict : losses.sum < start) :
    0<finish := by omega

end EP273.ConditionalHinge

#print axioms EP273.ConditionalHinge.align_hinge
#print axioms EP273.ConditionalHinge.retained_loss
#print axioms EP273.ConditionalHinge.product_loss
#print axioms EP273.ConditionalHinge.threshold_on_subset
#print axioms EP273.ConditionalHinge.c53_terminal

#print axioms EP273.ConditionalHinge.kernel_event_cap
#print axioms EP273.ConditionalHinge.kernel_retained_exact
#print axioms EP273.ConditionalHinge.integrated_product_loss
#print axioms EP273.ConditionalHinge.terminal_two_caps
#print axioms EP273.ConditionalHinge.asymmetric_terminal

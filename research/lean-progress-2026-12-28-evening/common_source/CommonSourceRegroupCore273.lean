import Lean

/-! Standalone exact algebra for the coarse residue-column evaluator.
The representation deliberately uses only core Lean. A row whose
first line is active has intercept ≤ height × slope. Distinct residue
rows ensure each shifted contribution enters once. -/
namespace EP273.SourceRegroupCore
set_option autoImplicit false
set_option maxHeartbeats 100000

def total {α : Type} (xs : List α) (f : α→Nat) : Nat :=
  match xs with | []=>0 | x::ys=>f x+total ys f

theorem total_congr {α : Type} (xs : List α) (f g : α→Nat)
    (h : ∀ x∈xs,f x=g x) : total xs f=total xs g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [total,h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem total_zero {α : Type} (xs : List α) : total xs (fun _=>0)=0 := by
  induction xs with | nil=>rfl | cons x xs ih=>simp [total,ih]

theorem total_add {α : Type} (xs : List α) (f g : α→Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [total,ih];omega

theorem total_mul {α : Type} (xs : List α) (f : α→Nat) (h : Nat) :
    h*total xs f=total xs (fun x=>h*f x) := by
  induction xs with | nil=>simp [total] | cons x xs ih=>simp [total,Nat.mul_add,ih]

theorem total_le {α : Type} (xs : List α) (f g : α→Nat)
    (h : ∀ x∈xs,f x≤g x) : total xs f≤total xs g := by
  induction xs with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>exact Nat.add_le_add (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))

theorem total_sub {α : Type} (xs : List α) (f g : α→Nat)
    (h : ∀ x∈xs,g x≤f x) : total xs f-total xs g=total xs (fun x=>f x-g x) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have h1:=h x (by simp)
    have ht:∀ y∈xs,g y≤f y:=fun y hy=>h y (by simp [hy])
    have h2:=total_le xs g f ht
    simp only [total,←ih ht];omega

theorem total_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil=>simp [total,total_zero]
  | cons x xs ih=>
    simp only [total,ih]
    rw [total_add]

theorem total_one_key (rs : List Nat) (r v : Nat) (hn : rs.Nodup) (hm : r∈rs) :
    total rs (fun x=>if x=r then v else 0)=v := by
  induction rs with
  | nil=>simp at hm
  | cons a rs ih=>
    obtain ⟨hnot,hn'⟩:=List.nodup_cons.mp hn
    simp only [List.mem_cons] at hm
    by_cases he:a=r
    · have hr:r∉rs:=by rwa [he] at hnot
      have hz:total rs (fun x=>if x=r then v else 0)=0 := by
        calc
          _ = total rs (fun _=>0) := by
            apply total_congr
            intro x hx
            exact if_neg (fun h : x=r=>hr (h ▸ hx))
          _ = 0 := total_zero rs
      simp [total,he,hz]
    · have hr:r∈rs:=hm.resolve_left (Ne.symm he)
      simp [total,he,ih hn' hr]

structure Row where
  coarse : Bool
  r1 : Nat
  r2 : Nat
  threshold : Nat
  slope1 : Nat
  intercept : Nat
  slope2 : Nat
  exactFee : Nat

def Row.Valid (a : Row) : Prop := ∀ h, a.threshold≤h→a.intercept≤h*a.slope1

def lineFee (a : Row) (h : Nat) : Nat := if a.threshold≤h then h*a.slope1-a.intercept else 0

def firstA (a : Row) (h r : Nat) : Nat :=
  if a.coarse=true∧a.r1=r then if a.threshold≤h then a.slope1 else 0 else 0

def secondA (a : Row) (r : Nat) : Nat := if a.coarse=true∧a.r2=r then a.slope2 else 0

def firstB (a : Row) (h r : Nat) : Nat :=
  if a.coarse=true∧a.r1=r then if a.threshold≤h then a.intercept else 0 else 0

def atomA (a : Row) (h r : Nat) : Nat := firstA a h r+secondA a r

def atomB (a : Row) (h r : Nat) : Nat := firstB a h r

theorem atom_valid (a : Row) (h r : Nat) (ha : a.Valid) : atomB a h r≤h*atomA a h r := by
  unfold atomB atomA firstA firstB
  by_cases h1 : a.coarse=true∧a.r1=r
  · simp only [if_pos h1]
    by_cases ht : a.threshold≤h
    · simp only [if_pos ht,Nat.mul_add]
      exact Nat.le_trans (ha h ht) (Nat.le_add_right _ _)
    · simp only [if_neg ht];exact Nat.zero_le _
  · simp only [if_neg h1];exact Nat.zero_le _

theorem atom_decomposed (a : Row) (h r : Nat) (ha : a.Valid) :
    h*atomA a h r-atomB a h r=
      (if a.coarse=true∧a.r1=r then lineFee a h else 0)+
      (if a.coarse=true∧a.r2=r then h*a.slope2 else 0) := by
  unfold atomA atomB firstA firstB secondA lineFee
  by_cases h1 : a.coarse=true∧a.r1=r
  · simp only [if_pos h1]
    by_cases h2 : a.coarse=true∧a.r2=r
    · simp only [if_pos h2]
      by_cases ht : a.threshold≤h
      · simp only [if_pos ht,Nat.mul_add]
        have hh:=ha h ht;omega
      · simp only [if_neg ht,Nat.zero_add,Nat.sub_zero]
    · simp only [if_neg h2,Nat.add_zero]
      by_cases ht : a.threshold≤h
      · simp only [if_pos ht]
      · simp only [if_neg ht,Nat.mul_zero,Nat.sub_zero]
  · simp only [if_neg h1,Nat.zero_add,Nat.sub_zero]
    by_cases h2 : a.coarse=true∧a.r2=r
    · simp only [if_pos h2]
    · simp only [if_neg h2,Nat.mul_zero]

def coarseFee (a : Row) (H : Nat→Nat) : Nat :=
  if a.coarse=true then lineFee a (H a.r1)+H a.r2*a.slope2 else 0

theorem keyed_sum (rs : List Nat) (r : Nat) (F : Nat→Nat) (hn : rs.Nodup) (hm : r∈rs) :
    total rs (fun x=>if r=x then F x else 0)=F r := by
  have he: total rs (fun x=>if r=x then F x else 0)=total rs (fun x=>if x=r then F r else 0) := by
    apply total_congr
    intro x hx
    by_cases h:x=r
    · simp [h]
    · rw [if_neg (Ne.symm h),if_neg h]
  rw [he]
  exact total_one_key rs r (F r) hn hm

theorem atom_sum (rs : List Nat) (a : Row) (H : Nat→Nat) (ha : a.Valid)
    (hn : rs.Nodup) (hr : a.coarse=true→a.r1∈rs∧a.r2∈rs) :
    total rs (fun r=>H r*atomA a (H r) r-atomB a (H r) r)=coarseFee a H := by
  have he : total rs (fun r=>H r*atomA a (H r) r-atomB a (H r) r)=
      total rs (fun r=>(if a.coarse=true∧a.r1=r then lineFee a (H r) else 0)+
        (if a.coarse=true∧a.r2=r then H r*a.slope2 else 0)) := by
    apply total_congr
    intro r _
    exact atom_decomposed a (H r) r ha
  rw [he,total_add]
  unfold coarseFee
  by_cases h:a.coarse=true
  · simp only [h,true_and,if_true]
    have h1:=keyed_sum rs a.r1 (fun r=>lineFee a (H r)) hn (hr h).1
    have h2:=keyed_sum rs a.r2 (fun r=>H r*a.slope2) hn (hr h).2
    rw [h1,h2]
  · simp [h,total_zero]

def sourceCoarse (rows : List Row) (rs : List Nat) (H : Nat→Nat) : Nat :=
  total rs (fun r=>H r*total rows (fun a=>atomA a (H r) r)-total rows (fun a=>atomB a (H r) r))

def sourceCell (rows : List Row) (rs : List Nat) (H : Nat→Nat) (missing hmax : Nat) : Nat :=
  sourceCoarse rows rs H+total rows Row.exactFee+hmax*missing

/-- Exact and independently rounded slopes/intercepts regroup into
individual semantic charges. No additional rounding, omission, or
cross-term subtraction arises. -/
theorem source_coarse_exact (rows : List Row) (rs : List Nat) (H : Nat→Nat)
    (hv : ∀ a∈rows,a.Valid) (hn : rs.Nodup)
    (hr : ∀ a∈rows,a.coarse=true→a.r1∈rs∧a.r2∈rs) :
    sourceCoarse rows rs H=total rows (fun a=>coarseFee a H) := by
  unfold sourceCoarse
  have he: total rs (fun r=>H r*total rows (fun a=>atomA a (H r) r)-total rows (fun a=>atomB a (H r) r))=
      total rs (fun r=>total rows (fun a=>H r*atomA a (H r) r-atomB a (H r) r)) := by
    apply total_congr
    intro r _
    rw [total_mul,total_sub]
    intro a ha
    exact atom_valid a (H r) r (hv a ha)
  rw [he,total_swap]
  apply total_congr
  intro a ha
  exact atom_sum rs a H (hv a ha) hn (hr a ha)

theorem source_cell_exact (rows : List Row) (rs : List Nat) (H : Nat→Nat) (missing hmax : Nat)
    (hv : ∀ a∈rows,a.Valid) (hn : rs.Nodup)
    (hr : ∀ a∈rows,a.coarse=true→a.r1∈rs∧a.r2∈rs) :
    sourceCell rows rs H missing hmax=
      total rows (fun a=>coarseFee a H+a.exactFee)+hmax*missing := by
  unfold sourceCell
  rw [source_coarse_exact rows rs H hv hn hr,total_add]

#print axioms atom_decomposed
#print axioms source_coarse_exact
#print axioms source_cell_exact
end EP273.SourceRegroupCore

import Std

/-! Exact inclusion-exclusion update underlying Grid44's signed CRT
intersection terms. The arithmetic CRT lemma supplies the cardinality of
each intersected cylinder; this file proves the signed representation. -/
namespace EP273.SignedCylinderExpansion
set_option autoImplicit false

abbrev Term (α : Type) := Int × (α → Bool)

def evalTerms {α : Type} (ts : List (Term α)) (x : α) : Int :=
  match ts with
  | [] => 0
  | t::rs => (if t.2 x then t.1 else 0) + evalTerms rs x

def negIntersect {α : Type} (p : α→Bool) (t : Term α) : Term α :=
  (-t.1, fun x => t.2 x && p x)

def expand {α : Type} (ts : List (Term α)) (p : α→Bool) : List (Term α) :=
  ts ++ ts.map (negIntersect p)

theorem eval_append {α : Type} (ts rs : List (Term α)) (x : α) :
    evalTerms (ts++rs) x = evalTerms ts x+evalTerms rs x := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih => simp [evalTerms,ih,Int.add_assoc]

theorem eval_negIntersect {α : Type} (ts : List (Term α)) (p : α→Bool) (x : α) :
    evalTerms (ts.map (negIntersect p)) x =
      if p x then -evalTerms ts x else 0 := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    cases h : p x <;> cases h' : t.2 x <;>
      simp [evalTerms,negIntersect,h,h',ih] <;> omega

theorem eval_expand {α : Type} (ts : List (Term α)) (p : α→Bool) (x : α) :
    evalTerms (expand ts p) x = if p x then 0 else evalTerms ts x := by
  rw [expand,eval_append,eval_negIntersect]
  cases h : p x <;> simp [h] <;> omega

def terms {α : Type} (ps : List (α→Bool)) : List (Term α) :=
  match ps with
  | [] => [(1,fun _ => true)]
  | p::rs => expand (terms rs) p

theorem eval_terms {α : Type} (ps : List (α→Bool)) (x : α) :
    evalTerms (terms ps) x = if ps.any (fun p => p x) then 0 else 1 := by
  induction ps with
  | nil => simp [terms,evalTerms]
  | cons p ps ih =>
    rw [terms,eval_expand,ih]
    cases h : p x <;> simp [h,List.any_cons]

def count {α : Type} (U : List α) (p : α→Bool) : Int :=
  match U with
  | [] => 0
  | x::xs => (if p x then 1 else 0)+count xs p

def signedCount {α : Type} (ts : List (Term α)) (U : List α)
    (fiber : α→Bool) : Int :=
  match ts with
  | [] => 0
  | t::rs => t.1 * count U (fun x=>t.2 x && fiber x) + signedCount rs U fiber

def pointwiseSum {α : Type} (ts : List (Term α)) (U : List α)
    (fiber : α→Bool) : Int :=
  match U with
  | [] => 0
  | x::xs => (if fiber x then evalTerms ts x else 0)+pointwiseSum ts xs fiber

theorem signedCount_cons {α : Type} (ts : List (Term α)) (x : α) (xs : List α)
    (fiber : α→Bool) :
    signedCount ts (x::xs) fiber =
      (if fiber x then evalTerms ts x else 0)+signedCount ts xs fiber := by
  induction ts with
  | nil => simp [signedCount,evalTerms]
  | cons t ts ih =>
    cases hf : fiber x <;> cases ht : t.2 x <;>
      simp [signedCount,count,evalTerms,hf,ht,ih,Int.mul_add] <;> omega

theorem signedCount_eq_pointwise {α : Type} (ts : List (Term α)) (U : List α)
    (fiber : α→Bool) :
    signedCount ts U fiber=pointwiseSum ts U fiber := by
  induction U with
  | nil =>
    induction ts with
    | nil => simp [signedCount,pointwiseSum]
    | cons t ts ih => simp [signedCount,count,pointwiseSum,ih]
  | cons x xs ih => rw [signedCount_cons,ih,pointwiseSum]

/-- Exact signed intersection sum for the live points in any fiber. -/
theorem signed_live_fiber {α : Type} (ps : List (α→Bool)) (U : List α)
    (fiber : α→Bool) :
    signedCount (terms ps) U fiber =
      count U (fun x => fiber x && !(ps.any (fun p=>p x))) := by
  rw [signedCount_eq_pointwise]
  induction U with
  | nil => rfl
  | cons x xs ih =>
    rw [pointwiseSum,eval_terms,count,ih]
    cases hf : fiber x <;> cases hp : ps.any (fun p=>p x) <;> simp [hf,hp]

end EP273.SignedCylinderExpansion
#print axioms EP273.SignedCylinderExpansion.eval_expand
#print axioms EP273.SignedCylinderExpansion.signed_live_fiber

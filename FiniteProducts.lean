import DenseCylinders
/-! Formal product-space avoidance for arbitrary finite dimensions.
The box budget is symbolic, not a verification of enumerated residues. -/
namespace EP273.FiniteProducts
open EP273.DenseCylinders
set_option autoImplicit false

def volume : List (List Nat) → Nat
  | [] => 1
  | rows::axes => rows.length * volume axes

inductive Box : List (List Nat) → Type where
  | nil : Box []
  | free {rows : List Nat} {axes : List (List Nat)} :
      Box axes → Box (rows::axes)
  | hit {rows : List Nat} {axes : List (List Nat)} :
      (Nat → Bool) → Box axes → Box (rows::axes)

def Box.isFree {axes : List (List Nat)} : Box axes → Bool
  | .nil => true
  | .free tail => tail.isFree
  | .hit _ _ => false

def Box.cost {axes : List (List Nat)} : Box axes → Nat
  | .nil => 1
  | @Box.free rows _ tail => rows.length * tail.cost
  | @Box.hit rows _ p tail => 3 * (rows.filter p).length * tail.cost

theorem freeCost {axes : List (List Nat)} (b : Box axes) (h : b.isFree=true) :
    b.cost=volume axes := by
  induction b with
  | nil => rfl
  | free t ih => simp [Box.cost,volume, ih h]
  | hit _ _ => simp [Box.isFree] at h

def Box.matches {axes : List (List Nat)} : Box axes → List Nat → Bool
  | .nil, [] => true
  | .free t, i::xs => t.matches xs
  | .hit p t, i::xs => p i && t.matches xs
  | _, _ => false

def Valid : List (List Nat) → List Nat → Prop
  | [], [] => True
  | rows::axes, i::xs => i∈rows ∧ Valid axes xs
  | _, _ => False

def freeTails {rows : List Nat} {axes : List (List Nat)} :
    List (Box (rows::axes)) → List (Box axes)
  | [] => []
  | .free t :: bs => t :: freeTails bs
  | .hit _ _ :: bs => freeTails bs

def singles {rows : List Nat} {axes : List (List Nat)} :
    List (Box (rows::axes)) → List (Nat → Bool)
  | [] => []
  | .free _ :: bs => singles bs
  | .hit p t :: bs => if t.isFree then p::singles bs else singles bs

def mixed {rows : List Nat} {axes : List (List Nat)} :
    List (Box (rows::axes)) → List ((Nat→Bool) × Nat)
  | [] => []
  | .free _ :: bs => mixed bs
  | .hit p t :: bs => if t.isFree then mixed bs else (p,t.cost)::mixed bs

def descend {rows : List Nat} {axes : List (List Nat)} (i : Nat) :
    List (Box (rows::axes)) → List (Box axes)
  | [] => []
  | .free t :: bs => t :: descend i bs
  | .hit p t :: bs => if p i then t::descend i bs else descend i bs

/-- The full budget decomposes exactly into the three terms of
cylinderStep. No labels or intersections are counted twice. -/
theorem budgetDecomposition {rows : List Nat} {axes : List (List Nat)}
    (bs : List (Box (rows::axes))) :
    wt bs Box.cost = rows.length * wt (freeTails bs) Box.cost +
      3*volume axes*wt (singles bs) (fun p => (rows.filter p).length) +
      3*mixedTotal rows (mixed bs) := by
  induction bs with
  | nil => simp [wt,freeTails,singles,mixed,mixedTotal]
  | cons b bs ih =>
    cases b with
    | free t =>
      simp only [wt_cons,Box.cost,freeTails,singles,mixed,Nat.mul_add]
      rw [ih]
      omega
    | hit p t =>
      by_cases h : t.isFree=true
      · simp only [wt_cons,Box.cost,freeTails,singles,mixed,h,if_true,mixedTotal]
        rw [freeCost t h, ih]
        simp only [Nat.mul_add]
        have eq : 3*(rows.filter p).length*volume axes =
          3*volume axes*(rows.filter p).length := by ac_rfl
        rw [eq]
        unfold mixedTotal at *
        omega
      · have hf : t.isFree=false := by cases e:t.isFree <;> simp_all
        simp only [wt_cons,Box.cost,freeTails,singles,mixed,hf,Bool.false_eq_true,if_false,mixedTotal]
        rw [ih,Nat.mul_add]
        have eq : 3*((rows.filter p).length*t.cost)=3*(rows.filter p).length*t.cost := by rw [Nat.mul_assoc]
        rw [eq]
        unfold mixedTotal at *
        omega

theorem descendCost {rows : List Nat} {axes : List (List Nat)}
    (bs : List (Box (rows::axes))) (i : Nat)
    (h : (singles bs).any (fun p => p i)=false) :
    wt (descend i bs) Box.cost =
      wt (freeTails bs) Box.cost + mixedRow (mixed bs) i := by
  induction bs with
  | nil => simp [wt,descend,freeTails,mixed,mixedRow]
  | cons b bs ih =>
    cases b with
    | free t =>
      simp only [singles] at h
      simp only [descend,freeTails,mixed,wt_cons]
      rw [ih h]
      omega
    | hit p t =>
      by_cases ht : t.isFree=true
      · simp only [singles,ht,if_true,List.any_cons,Bool.or_eq_false_iff] at h
        obtain ⟨hp,hs⟩ := h
        simp only [descend,freeTails,mixed,ht,if_true,hp,Bool.false_eq_true,if_false]
        exact ih hs
      · have hf : t.isFree=false := by cases e:t.isFree <;> simp_all
        simp only [singles,hf,Bool.false_eq_true,if_false] at h
        cases hp:p i <;>
          simp [descend,freeTails,mixed,mixedRow,hf,hp,wt_cons,ih h] <;>
          unfold mixedRow at ih <;> omega

theorem descendNonfree {rows : List Nat} {axes : List (List Nat)}
    (bs : List (Box (rows::axes))) (i : Nat)
    (hn : ∀ b ∈ bs, b.isFree=false)
    (h : (singles bs).any (fun p => p i)=false) :
    ∀ b ∈ descend i bs, b.isFree=false := by
  induction bs with
  | nil => simp [descend]
  | cons b bs ih =>
    have ht : ∀ c ∈ bs,c.isFree=false := by
      intro c hc; exact hn c (List.mem_cons_of_mem _ hc)
    cases b with
    | free t =>
      simp only [singles] at h
      intro c hc
      simp only [descend,List.mem_cons] at hc
      rcases hc with e|hc
      · subst c
        exact hn (.free t) (by simp)
      · exact ih ht h c hc
    | hit p t =>
      by_cases hf : t.isFree=true
      · simp only [singles,hf,if_true,List.any_cons,Bool.or_eq_false_iff] at h
        obtain ⟨hp,hs⟩ := h
        simp only [descend,hp,Bool.false_eq_true,if_false]
        exact ih ht hs
      · have tf : t.isFree=false := by cases e:t.isFree <;> simp_all
        simp only [singles,tf,Bool.false_eq_true,if_false] at h
        cases hp:p i
        · simpa [descend,hp] using ih ht h
        · intro c hc
          simp [descend,hp] at hc
          rcases hc with e|hc
          · subst c; exact tf
          · exact ih ht h c hc

theorem liftAvoid {rows : List Nat} {axes : List (List Nat)}
    (bs : List (Box (rows::axes))) (i : Nat) (xs : List Nat)
    (h : ∀ b ∈ descend i bs, b.matches xs=false) :
    ∀ b ∈ bs, b.matches (i::xs)=false := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have ht : ∀ c ∈ descend i bs,c.matches xs=false := by
      intro c hc
      apply h
      cases b with
      | free t => simp [descend,hc]
      | hit p t => cases hp:p i <;> simp [descend,hp,hc]
    intro c hc
    rcases List.mem_cons.mp hc with e|hc
    · subst c
      cases b with
      | free t => exact h t (by simp [descend])
      | hit p t =>
        cases hp:p i
        · simp [Box.matches,hp]
        · have z := h t (by simp [descend,hp])
          simp [Box.matches,hp,z]
    · exact ih ht c hc

theorem volumePos (axes : List (List Nat))
    (h : ∀ rows ∈ axes, 0<rows.length) : 0<volume axes := by
  induction axes with
  | nil => decide
  | cons a as ia =>
    unfold volume
    exact Nat.mul_pos (h a (by simp))
      (ia (fun r hr => h r (List.mem_cons_of_mem _ hr)))

/-- Universal avoidance theorem for arbitrary-dimensional finite
products with nonempty axes. Every forbidden box must constrain
at least one axis. Its normalized cost is its density times 3^k
for k constrained axes. Total normalized cost ≤ 1 gives avoidance.
The proof uses induction on dimensions and avoids enumerating
assignments. -/
theorem avoid (axes : List (List Nat)) (bs : List (Box axes))
    (nonemptyAxes : ∀ rows ∈ axes, 0<rows.length)
    (nontrivial : ∀ b ∈ bs,b.isFree=false)
    (budget : wt bs Box.cost ≤ volume axes) :
    ∃ xs, Valid axes xs ∧ ∀ b ∈ bs,b.matches xs=false := by
  induction axes with
  | nil =>
    have h : bs=[] := by
      cases bs with
      | nil => rfl
      | cons b bs =>
        cases b
        have hf := nontrivial .nil (by simp)
        simp [Box.isFree] at hf
    subst bs
    exact ⟨[],True.intro,by simp⟩
  | cons rows axes ih =>
    have qp := nonemptyAxes rows (by simp)
    have rest : ∀ r ∈ axes, 0<r.length := by
      intro r hr; exact nonemptyAxes r (List.mem_cons_of_mem _ hr)
    have dp := volumePos axes rest
    rw [budgetDecomposition] at budget
    obtain ⟨g,hg,hc,hrow⟩ := cylinderStep rows (singles bs) (mixed bs)
      rows.length (volume axes) (wt (freeTails bs) Box.cost) rfl qp dp budget
    have ng : g≠[] := by intro e; rw [e] at hc; simp at hc; omega
    cases eg:g with
    | nil => contradiction
    | cons i is =>
      have hi : i∈g := by rw [eg]; simp
      obtain ⟨hs, hb⟩ := hrow i hi
      have hbudget : wt (descend i bs) Box.cost≤volume axes := by
        rw [descendCost bs i hs]
        exact hb
      obtain ⟨xs,hxs,ha⟩ := ih (descend i bs) rest
        (descendNonfree bs i nontrivial hs) hbudget
      have hir : i∈rows := hg.subset hi
      exact ⟨i::xs, ⟨hir,hxs⟩,liftAvoid bs i xs ha⟩


/-- A symbolic tree of admissible prefixes. Its branching inequality
certifies a conditional density cap of 3/2 at every coordinate. -/
inductive CapTree : (axes : List (List Nat)) → List (Box axes) → Prop where
  | leaf : CapTree [] []
  | node {rows : List Nat} {axes : List (List Nat)}
      {bs : List (Box (rows::axes))} (g : List Nat) :
      g.Sublist rows →
      2*rows.length ≤ 3*g.length →
      (∀ i ∈ g, CapTree axes (descend i bs)) →
      CapTree (rows::axes) bs

theorem capTree (axes : List (List Nat)) (bs : List (Box axes))
    (nonemptyAxes : ∀ rows ∈ axes, 0<rows.length)
    (nontrivial : ∀ b ∈ bs,b.isFree=false)
    (budget : wt bs Box.cost ≤ volume axes) :
    CapTree axes bs := by
  induction axes with
  | nil =>
    have h : bs=[] := by
      cases bs with
      | nil => rfl
      | cons b bs =>
        cases b
        have hf := nontrivial .nil (by simp)
        simp [Box.isFree] at hf
    subst bs
    exact CapTree.leaf
  | cons rows axes ih =>
    have qp := nonemptyAxes rows (by simp)
    have rest : ∀ r ∈ axes, 0<r.length := by
      intro r hr; exact nonemptyAxes r (List.mem_cons_of_mem _ hr)
    have dp := volumePos axes rest
    rw [budgetDecomposition] at budget
    obtain ⟨g,hg,hc,hrow⟩ := cylinderStep rows (singles bs) (mixed bs)
      rows.length (volume axes) (wt (freeTails bs) Box.cost) rfl qp dp budget
    apply CapTree.node g hg hc
    intro i hi
    obtain ⟨hs,hb⟩ := hrow i hi
    apply ih (descend i bs) rest (descendNonfree bs i nontrivial hs)
    rw [descendCost bs i hs]
    exact hb

/-- Exact cardinality interface for CRT cylinders. A constrained
coordinate with divisibility factor d has exactly q/d matching
values, expressed without division as count*d=q. -/
inductive ExactWidths : {axes : List (List Nat)} → Box axes → Nat → Nat → Prop where
  | nil : ExactWidths Box.nil 1 0
  | free {rows : List Nat} {axes : List (List Nat)}
      {b : Box axes} {m k : Nat} :
      ExactWidths b m k → ExactWidths (Box.free (rows:=rows) b) m k
  | hit {rows : List Nat} {axes : List (List Nat)}
      {b : Box axes} {p : Nat → Bool} {m k d : Nat} :
      (rows.filter p).length*d=rows.length →
      ExactWidths b m k →
      ExactWidths (Box.hit (rows:=rows) p b) (d*m) (k+1)

theorem exactWidthCost {axes : List (List Nat)} (b : Box axes) (m k : Nat)
    (h : ExactWidths b m k) : b.cost*m=volume axes*3^k := by
  induction h with
  | nil => rfl
  | free h ih =>
    simp only [Box.cost,volume]
    rw [Nat.mul_assoc,ih]
    ac_rfl
  | @hit rows axes b p m k d hd h ih =>
    simp only [Box.cost,volume,Nat.pow_succ]
    calc
      _ = 3*(((rows.filter p).length*d)*(b.cost*m)) := by ac_rfl
      _ = _ := by rw [hd,ih]; ac_rfl

/-- A cover of nonempty axes by boxes with at least one constraint each exceeds the budget. -/
theorem coveringOverBudget (axes : List (List Nat)) (bs : List (Box axes))
    (nonemptyAxes : ∀ rows ∈ axes, 0<rows.length)
    (nontrivial : ∀ b ∈ bs,b.isFree=false)
    (cover : ∀ xs, Valid axes xs →
      ∃ b ∈ bs, b.matches xs=true) :
    volume axes < wt bs Box.cost := by
  by_cases h : volume axes < wt bs Box.cost
  · exact h
  · have hb : wt bs Box.cost ≤ volume axes := by omega
    obtain ⟨xs,hv,ha⟩ := avoid axes bs nonemptyAxes nontrivial hb
    obtain ⟨b,hm,ht⟩ := cover xs hv
    have hf := ha b hm
    rw [hf] at ht
    contradiction

end EP273.FiniteProducts

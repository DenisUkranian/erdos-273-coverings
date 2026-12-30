/- Generic exact integer arithmetic checks for a shared-residue certificate.
   All rational measures may be multiplied by a common positive denominator.
   The analytic hypotheses are deliberately explicit: no covering theorem or
   universal numeric tariff is asserted here. -/

def jbsum (xs : List Nat) : Nat := xs.sum

inductive JBLe : List Nat → List Nat → Prop where
  | nil : JBLe [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → JBLe xs ys → JBLe (x::xs) (y::ys)

theorem jb_sum_le (xs ys : List Nat)
    (h : JBLe xs ys) : jbsum xs ≤ jbsum ys := by
  induction h with
  | nil => simp [jbsum]
  | @cons x y xs ys hxy hrest ih =>
    simp only [jbsum, List.sum_cons] at *
    omega

/-- A hypothetical cover must pay the live mass using disjoint block budgets
    and one absolute tail budget. A strict certificate makes this impossible. -/
theorem joint_budget_no_cover (live tail : Nat) (actual upper : List Nat)
    (hCover : live ≤ tail + jbsum actual)
    (hBlocks : JBLe actual upper)
    (hCertificate : tail + jbsum upper < live) : False := by
  have h := jb_sum_le actual upper hBlocks
  omega

/-- An actual residue choice has to be the SAME choice in each fibre.
    A certified upper bound for every shared choice therefore applies to it. -/
theorem shared_choice_bound (Choice : Type) (cost : Choice → Nat)
    (upper : Nat) (actualChoice : Choice)
    (hMax : ∀ c, cost c ≤ upper) : cost actualChoice ≤ upper :=
  hMax actualChoice

/-- Combining upper bounds exactly over two disjoint blocks can only improve
    the separated upper bound, provided the joint union cost is subadditive.
    This checks the arithmetic comparison, not the geometric hypothesis. -/
theorem joint_block_bound (a b ab ua ub : Nat)
    (ha : a ≤ ua) (hb : b ≤ ub) (hUnion : ab ≤ a + b) :
    ab ≤ ua + ub := by omega

/-- Fixed-point inclusion transfers cannot turn a merely capped search into
    an accepted proof: the source must already carry a true certificate. -/
theorem transport_no_cover {A B : Prop} (transport : A → B)
    (hB : ¬ B) : ¬ A := fun hA => hB (transport hA)

#print axioms joint_budget_no_cover
#print axioms shared_choice_bound
#print axioms joint_block_bound
#print axioms transport_no_cover

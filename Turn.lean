import Pair107
/-! Exact comparisons for the two independent inputs and their
conditional combination. The analytic deductions themselves are external. -/
namespace EP273.Ledger
set_option autoImplicit false

def advance : Q := plus (plus merged arcSaving) (5606196063811+1388165055884,2^55)
def turns : Q := (7398875786+474938249766,2^55)
def both : Q := plus advance turns

theorem advanceBounds :
    check full 159323513944 advance = true ∧
    check late 40506705566 advance = true ∧
    check full 159299513944 (plus advance (6755399442,2^48)) = true ∧
    check late 40482705566 (plus advance (6755399442,2^48)) = true := by
  decide +kernel

theorem turnBounds :
    same turns (30146070347,2^51) = true ∧
    roundAfter arcFull (plus arcSaving turns) 160705121218 = true ∧
    roundAfter arcLate (plus arcSaving turns) 41888312839 = true ∧
    roundAfter arcFull (plus (plus arcSaving turns) (6755399442,2^48)) 160681121218 = true ∧
    roundAfter arcLate (plus (plus arcSaving turns) (6755399442,2^48)) 41864312839 = true := by
  decide +kernel

/-- These comparisons use an additional transfer hypothesis in applications. -/
theorem ifTransfer :
    check full 159310126400 both = true ∧
    check late 40493318021 both = true ∧
    check full 159286126400 (plus both (6755399442,2^48)) = true ∧
    check late 40469318021 (plus both (6755399442,2^48)) = true ∧
    10^12*turns.1 / turns.2 = 13387544 := by
  decide +kernel

end EP273.Ledger

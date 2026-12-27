/-! Exact arithmetic for the historical ledger. The input fractions
and the applicability of the deductions are external hypotheses. -/
namespace EP273.Ledger
set_option autoImplicit false

abbrev Q := Nat × Nat

def plus (x y : Q) : Q := (x.1*y.2+y.1*x.2, x.2*y.2)
def same (x y : Q) : Bool := x.1*y.2 == y.1*x.2 && x.2 > 0 && y.2 > 0

def giveBack239 : Q := (21224656474642604245643482662793872547487919,
  4797459309655643295675428747758213103285438513152)
def giveBack241 : Q := (319100606635347894185933094006786952393678975,
  153518697908980585461613719928262819305134032420864)
def giveBack251 : Q := (14651264114459176848074046753604020285377846457,
  15351869790898058546161371992826281930513403242086400)
def giveBack257 : Q := (2845522290343085972071416172823383288328294297471,
  7860157332939805975634622460327056348422862459948236800)

def refund : Q := (12291879548946087899333476903707522883760464338611,
  1572031466587961195126924492065411269684572491989647360)
def deductions : Q :=
  (7708054918556 + 639821261154 + 388459711102 + 241163647241, 2^55)
def full : Q := (7675749972963949962381111369210826594902311800748568481227803753,
  47974593096556432956754287477582131032854385131520000000000000000)
def late : Q := (7832960843575659513056715290927230174060617486634417509,
  190215807457143304610357863539914763631833271530747330560)

theorem restore : same refund
    (plus (plus giveBack239 giveBack241) (plus giveBack251 giveBack257)) = true := by
  decide +kernel

/-- x + refund - deductions is strictly below n trillionths,
and rounding up to a whole trillionth gives exactly n. -/
def check (x : Q) (n : Nat) (credits : Q := deductions) : Bool :=
  let y := plus x refund
  let z := plus credits (n, 10^12)
  let u := plus credits (n-1, 10^12)
  y.2 > 0 && z.2 > 0 && u.2 > 0 &&
    y.1*z.2 < z.1*y.2 && y.1*u.2 > u.1*y.2

theorem corrected : check full 159754788846 = true ∧ check late 40937980468 = true := by
  decide +kernel

/-- Two further external deductions. The second covers a separate
range above 20,000. No geometric discount enters the tree threshold. -/
def extended : Q := plus deductions (3138441795338 + 441549972696, 2^55)

theorem checkpoint : check full 159655424114 extended = true ∧
    check late 40838615736 extended = true ∧
    check full 159631424114 (plus extended (6755399442,2^48)) = true ∧
    check late 40814615736 (plus extended (6755399442,2^48)) = true := by
  decide +kernel

/-- Price jobs DA to DW and two later deductions from the separate
calculation above the individual range. -/
def next : Q := plus extended (2951848358511 + 17825678566 + 915293693, 2^55)

theorem latest : check full 159572973697 next = true ∧
    check late 40756165319 next = true := by
  decide +kernel

/-- Prefix ranges used in three external ledgers. Only their support
separation and the arithmetic below are verified in this module. -/
def before (q l : Nat) : Prop :=
  20000 < q ∧ q ≤ 150000 ∧
  l ≤ (if q ≤ 40000 then 1601 else if q ≤ 60000 then 547 else if q ≤ 100000 then 199 else 59)

def paired (q l : Nat) : Prop :=
  20000 < q ∧ q ≤ 100000 ∧ (l ≤ 59 ∨ ∃ p t : Nat, 1 < p ∧ 1 < t ∧ l = p*t)

def band (q l : Nat) : Prop :=
  (20000 < q ∧ q ≤ 30000 ∧ 1601 < l ∧ l ≤ 2203) ∨
  (30000 < q ∧ q ≤ 40000 ∧ 1601 < l ∧ l ≤ 1901) ∨
  (40000 < q ∧ q ≤ 60000 ∧ 547 < l ∧ l ≤ 863) ∨
  (60000 < q ∧ q ≤ 100000 ∧ 199 < l ∧ l ≤ 347) ∨
  (100000 < q ∧ q ≤ 150000 ∧ 59 < l ∧ l ≤ 127) ∨
  (150000 < q ∧ q ≤ 250000 ∧ (l = 1 ∨ (17 ≤ l ∧ l ≤ 37)))

def more (q l : Nat) : Prop :=
  (20000 < q ∧ q ≤ 30000 ∧ 2203 < l ∧ l ≤ 2441) ∨
  (30000 < q ∧ q ≤ 40000 ∧ 1901 < l ∧ l ≤ 2111)

theorem separate (q l : Nat) (inRange : band q l ∨ more q l)
    (simple : ∀ p t : Nat, 1 < p → 1 < t → l ≠ p*t) :
    ¬before q l ∧ ¬paired q l ∧ ¬(band q l ∧ more q l) := by
  unfold band more at *
  refine ⟨?_,?_,?_⟩
  · unfold before
    split <;> first | omega | (split <;> first | omega | (split <;> omega))
  · rintro ⟨a,b,c|⟨p,t,h,k,e⟩⟩
    · omega
    exact simple p t h k e
  · omega

def crossCheck : Q := plus EP273.Ledger.next (20243721806 + 3929590015,2^55)

theorem parallelBounds : check full 159572302753 crossCheck = true ∧
    check late 40755494375 crossCheck = true ∧
    check full 159548302753 (plus crossCheck (6755399442,2^48)) = true ∧
    check late 40731494375 (plus crossCheck (6755399442,2^48)) = true := by
  decide +kernel

/-- The 23 jobs in the next calculation, after both sieve bands.
The numerical savings and the loss model remain external inputs. -/
def merged : Q := plus crossCheck (1702693803358,2^55)

theorem merge3042 : check full 159525043507 merged = true ∧
    check late 40708235128 merged = true ∧
    check full 159501043507 (plus merged (6755399442,2^48)) = true ∧
    check late 40684235128 (plus merged (6755399442,2^48)) = true := by
  decide +kernel

end EP273.Ledger

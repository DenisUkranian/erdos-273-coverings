import OuterActualExactCharge273

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 250000

/-- Generic exact data for ordered charges h_p and dummy fractions d_p.
The dummy-zero condition is what makes the ratio key total at zero. -/
structure DummyOrderData where
  hNum : Nat→Nat
  hDen : Nat→Nat
  C : Nat→Nat
  dummy : Nat→Nat
  hDenPos : ∀ p,0<hDen p
  CPos : ∀ p,0<C p
  dummyLe : ∀ p,dummy p≤C p
  hZero : ∀ p,dummy p=0→hNum p=0

def DummyOrderData.real (D : DummyOrderData) (p : Nat) : Nat := D.C p-D.dummy p
def DummyOrderData.keyNum (D : DummyOrderData) (p : Nat) : Nat := D.hNum p*D.C p
def DummyOrderData.keyDen (D : DummyOrderData) (p : Nat) : Nat :=
  if D.dummy p=0 then 1 else D.hDen p*D.dummy p

def DummyOrderData.le (D : DummyOrderData) (a b : Nat) : Bool :=
  decide (D.keyNum a*D.keyDen b≤D.keyNum b*D.keyDen a)

theorem DummyOrderData.keyDen_pos (D : DummyOrderData) (p : Nat) : 0<D.keyDen p := by
  unfold DummyOrderData.keyDen
  by_cases h:D.dummy p=0
  · simp [h]
  · rw [if_neg h]
    exact Nat.mul_pos (D.hDenPos p) (by omega)

theorem DummyOrderData.real_add_dummy (D : DummyOrderData) (p : Nat) :
    D.real p+D.dummy p=D.C p := Nat.sub_add_cancel (D.dummyLe p)

theorem DummyOrderData.le_total (D : DummyOrderData) (a b : Nat) :
    (D.le a b || D.le b a)=true := by
  rcases Nat.le_total (D.keyNum a*D.keyDen b) (D.keyNum b*D.keyDen a) with h|h
  · simp [DummyOrderData.le,h]
  · simp [DummyOrderData.le,h]

theorem DummyOrderData.le_trans (D : DummyOrderData) (a b c : Nat)
    (hab : D.le a b=true) (hbc : D.le b c=true) : D.le a c=true := by
  unfold DummyOrderData.le at *
  have h1:=decide_eq_true_eq.mp hab
  have h2:=decide_eq_true_eq.mp hbc
  apply decide_eq_true_eq.mpr
  apply Nat.le_of_mul_le_mul_right _ (D.keyDen_pos b)
  calc
    _=(D.keyNum a*D.keyDen b)*D.keyDen c := by ac_rfl
    _≤(D.keyNum b*D.keyDen a)*D.keyDen c := Nat.mul_le_mul_right _ h1
    _=(D.keyNum b*D.keyDen c)*D.keyDen a := by ac_rfl
    _≤(D.keyNum c*D.keyDen b)*D.keyDen a := Nat.mul_le_mul_right _ h2
    _=_ := by ac_rfl

/-- Without division, the ratio ordering is precisely the sufficient
cross inequality h_a*d_b≤h_b*d_a. If a or b has zero dummy mass,
both sides are zero, independently of its zero-key placement. -/
theorem DummyOrderData.le_exchange (D : DummyOrderData) (a b : Nat)
    (h : D.le a b=true) :
    D.keyNum a*D.hDen b*D.dummy b≤D.keyNum b*D.hDen a*D.dummy a := by
  by_cases ha:D.dummy a=0
  · have hna:=D.hZero a ha
    simp [DummyOrderData.keyNum,ha,hna]
  · by_cases hb:D.dummy b=0
    · have hnb:=D.hZero b hb
      simp [DummyOrderData.keyNum,hb,hnb]
    · unfold DummyOrderData.le at h
      have hh:=decide_eq_true_eq.mp h
      simpa [DummyOrderData.keyDen,ha,hb,Nat.mul_assoc] using hh

/-- Order-independent product denominator. The numerator is evaluated by
the exact recurrence h_p+(1-d_p)*remaining_charge. -/
def DummyOrderData.den (D : DummyOrderData) (ps : List Nat) : Nat :=
  prod (fun p=>D.hDen p*D.C p) ps

def DummyOrderData.num (D : DummyOrderData) : List Nat→Nat
  | []=>0
  | p::ps=>D.keyNum p*D.den ps+D.real p*D.hDen p*D.num ps

theorem DummyOrderData.den_pos (D : DummyOrderData) (ps : List Nat) : 0<D.den ps :=
  prod_pos _ _ (fun p _=>Nat.mul_pos (D.hDenPos p) (D.CPos p))

theorem DummyOrderData.den_perm (D : DummyOrderData) (ps qs : List Nat) (h : ps.Perm qs) :
    D.den ps=D.den qs := lop_prod_perm _ _ _ h

/-- Local cleared-denominator inequality from the ratio comparison. -/
theorem DummyOrderData.exchange_coefficient (D : DummyOrderData) (a b : Nat)
    (h : D.le a b=true) :
    D.keyNum a*(D.hDen b*D.C b)+D.real a*D.hDen a*D.keyNum b≤
    D.keyNum b*(D.hDen a*D.C a)+D.real b*D.hDen b*D.keyNum a := by
  have hh:=D.le_exchange a b h
  calc
    _=D.keyNum a*D.hDen b*D.dummy b+
        (D.keyNum a*D.hDen b*D.real b+D.real a*D.hDen a*D.keyNum b) := by
      rw [←D.real_add_dummy b,Nat.mul_add,Nat.mul_add]
      ac_rfl
    _≤D.keyNum b*D.hDen a*D.dummy a+
        (D.keyNum a*D.hDen b*D.real b+D.real a*D.hDen a*D.keyNum b) :=
      Nat.add_le_add_right hh _
    _=_ := by
      rw [←D.real_add_dummy a,Nat.mul_add,Nat.mul_add]
      ac_rfl

/-- Sorting the adjacent pair in nondecreasing ratio cannot increase
the exact order numerator, with an arbitrary suffix. -/
theorem DummyOrderData.adjacent_head (D : DummyOrderData) (a b : Nat) (post : List Nat)
    (h : D.le a b=true) : D.num (a::b::post)≤D.num (b::a::post) := by
  have hh:=D.exchange_coefficient a b h
  change D.keyNum a*((D.hDen b*D.C b)*D.den post)+
      D.real a*D.hDen a*(D.keyNum b*D.den post+D.real b*D.hDen b*D.num post)≤
    D.keyNum b*((D.hDen a*D.C a)*D.den post)+
      D.real b*D.hDen b*(D.keyNum a*D.den post+D.real a*D.hDen a*D.num post)
  calc
    _=(D.keyNum a*(D.hDen b*D.C b)+D.real a*D.hDen a*D.keyNum b)*D.den post+
        D.real a*D.hDen a*D.real b*D.hDen b*D.num post := by
      rw [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _≤(D.keyNum b*(D.hDen a*D.C a)+D.real b*D.hDen b*D.keyNum a)*D.den post+
        D.real a*D.hDen a*D.real b*D.hDen b*D.num post :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
    _=_ := by
      rw [Nat.mul_add,Nat.add_mul]
      ac_rfl

theorem DummyOrderData.prepend_mono (D : DummyOrderData) (p : Nat) (xs ys : List Nat)
    (hden : D.den xs=D.den ys) (hn : D.num xs≤D.num ys) :
    D.num (p::xs)≤D.num (p::ys) := by
  unfold DummyOrderData.num
  rw [hden]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _

theorem DummyOrderData.adjacent_exchange (D : DummyOrderData) (pre post : List Nat) (a b : Nat)
    (h : D.le a b=true) :
    D.num (pre++a::b::post)≤D.num (pre++b::a::post) := by
  induction pre with
  | nil => exact D.adjacent_head a b post h
  | cons p pre ih =>
    apply D.prepend_mono
    · exact D.den_perm _ _ (List.Perm.append_left pre (List.Perm.swap b a post))
    · exact ih

theorem DummyOrderData.adjacent_tie (D : DummyOrderData) (pre post : List Nat) (a b : Nat)
    (hab : D.le a b=true) (hba : D.le b a=true) :
    D.num (pre++a::b::post)=D.num (pre++b::a::post) :=
  Nat.le_antisymm (D.adjacent_exchange pre post a b hab) (D.adjacent_exchange pre post b a hba)

/-- Bring a minimum-key coordinate to the front, crossing any prefix. -/
theorem DummyOrderData.bring_front (D : DummyOrderData) (p : Nat) (pre post : List Nat)
    (h : ∀ q∈pre,D.le p q=true) :
    D.num (p::(pre++post))≤D.num (pre++p::post) := by
  induction pre with
  | nil=>exact Nat.le_refl _
  | cons q pre ih =>
    change D.num (p::q::(pre++post))≤D.num (q::(pre++p::post))
    apply Nat.le_trans (D.adjacent_head p q (pre++post) (h q (by simp)))
    apply D.prepend_mono
    · exact D.den_perm _ _ List.perm_middle.symm
    · exact ih (fun r hr=>h r (by simp [hr]))

/-- Every sorted ordering is globally optimal among all permutations.
This proof does not depend on a particular sorting implementation. -/
theorem DummyOrderData.sorted_minimal (D : DummyOrderData) (xs ys : List Nat)
    (hs : xs.Pairwise (fun a b=>D.le a b=true)) (hp : xs.Perm ys) :
    D.num xs≤D.num ys := by
  induction xs generalizing ys with
  | nil => rw [←hp.nil_eq]; exact Nat.le_refl _
  | cons p xs ih =>
    have hh:=List.pairwise_cons.mp hs
    have hmem:p∈ys := hp.mem_iff.mp (by simp)
    obtain ⟨pre,post,rfl⟩:=List.append_of_mem hmem
    have htail : xs.Perm (pre++post) := (hp.trans List.perm_middle).cons_inv
    apply Nat.le_trans (D.prepend_mono p xs (pre++post) (D.den_perm _ _ htail)
      (ih _ hh.2 htail))
    apply D.bring_front
    intro q hq
    exact hh.1 q (htail.mem_iff.mpr (List.mem_append.mpr (Or.inl hq)))

def DummyOrderData.optimalOrder (D : DummyOrderData) (ps : List Nat) : List Nat :=
  ps.mergeSort D.le

theorem DummyOrderData.optimalOrder_perm (D : DummyOrderData) (ps : List Nat) :
    (D.optimalOrder ps).Perm ps := List.mergeSort_perm ps D.le

theorem DummyOrderData.optimalOrder_sorted (D : DummyOrderData) (ps : List Nat) :
    (D.optimalOrder ps).Pairwise (fun a b=>D.le a b=true) :=
  List.sorted_mergeSort D.le_trans D.le_total ps

theorem DummyOrderData.optimalOrder_minimal (D : DummyOrderData) (ps qs : List Nat)
    (hp : ps.Perm qs) : D.num (D.optimalOrder ps)≤D.num qs :=
  D.sorted_minimal _ _ (D.optimalOrder_sorted ps) ((D.optimalOrder_perm ps).trans hp)

/-- Moving a zero-dummy position never changes the value. The proof is
direct, because the recurrence contributes zero and multiplies by one. -/
theorem DummyOrderData.zero_dummy_adjacent (D : DummyOrderData) (pre post : List Nat)
    (a b : Nat) (ha : D.dummy a=0) :
    D.num (pre++a::b::post)=D.num (pre++b::a::post) := by
  -- The numeric zero coordinate is assigned the least ratio. To see
  -- the reverse inequality even for a positive-ratio coordinate, use
  -- the actual cross expression directly.
  have hna:=D.hZero a ha
  have hr : D.real a=D.C a := by simp [DummyOrderData.real,ha]
  have he : D.num (a::b::post)=D.num (b::a::post) := by
    change D.keyNum a*((D.hDen b*D.C b)*D.den post)+
        D.real a*D.hDen a*(D.keyNum b*D.den post+D.real b*D.hDen b*D.num post)=
      D.keyNum b*((D.hDen a*D.C a)*D.den post)+
        D.real b*D.hDen b*(D.keyNum a*D.den post+D.real a*D.hDen a*D.num post)
    simp only [DummyOrderData.keyNum,hna,Nat.zero_mul,Nat.zero_add,hr,Nat.mul_zero]
    rw [Nat.mul_add]
    ac_rfl
  induction pre with
  | nil=>exact he
  | cons p pre ih =>
    change D.keyNum p*D.den (pre++a::b::post)+D.real p*D.hDen p*D.num (pre++a::b::post)=
      D.keyNum p*D.den (pre++b::a::post)+D.real p*D.hDen p*D.num (pre++b::a::post)
    rw [show D.den (pre++a::b::post)=D.den (pre++b::a::post) from
      D.den_perm _ _ (List.Perm.append_left pre (List.Perm.swap b a post)),ih]

#print axioms DummyOrderData.adjacent_exchange
#print axioms DummyOrderData.adjacent_tie
#print axioms DummyOrderData.sorted_minimal
#print axioms DummyOrderData.optimalOrder_minimal
#print axioms DummyOrderData.zero_dummy_adjacent
end EP273.CliqueLLL

namespace EP273.CliqueLLL
open EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 250000

def DummyOrderData.termNum (D : DummyOrderData) (ps : List Nat) (p : Nat) : Nat :=
  D.hNum p*prod D.real (firstBefore p ps)

def DummyOrderData.termDen (D : DummyOrderData) (ps : List Nat) (p : Nat) : Nat :=
  D.hDen p*prod D.C (firstBefore p ps)

/-- Individual contribution scaled to the order-independent product
denominator. The scaling uses neither integer division nor rounding. -/
def DummyOrderData.scaledTerm (D : DummyOrderData) (p : Nat) : List Nat→Nat
  | []=>0
  | q::qs=>if p=q then D.keyNum q*D.den qs
           else D.real q*D.hDen q*D.scaledTerm p qs

theorem DummyOrderData.termNum_cons (D : DummyOrderData) (p q : Nat) (ps : List Nat)
    (h : p≠q) : D.termNum (q::ps) p=D.real q*D.termNum ps p := by
  simp only [DummyOrderData.termNum,firstBefore,Ne.symm h,if_false,prod]
  ac_rfl

theorem DummyOrderData.termDen_cons (D : DummyOrderData) (p q : Nat) (ps : List Nat)
    (h : p≠q) : D.termDen (q::ps) p=D.C q*D.termDen ps p := by
  simp only [DummyOrderData.termDen,firstBefore,Ne.symm h,if_false,prod]
  ac_rfl

theorem DummyOrderData.scaledTerm_mul_den (D : DummyOrderData) (ps : List Nat) (p : Nat)
    (hp : p∈ps) :
    D.scaledTerm p ps*D.termDen ps p=D.termNum ps p*D.den ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    by_cases he:p=q
    · subst q
      simp only [DummyOrderData.scaledTerm,if_true,DummyOrderData.termDen,DummyOrderData.termNum,
        firstBefore,prod,DummyOrderData.keyNum,DummyOrderData.den,Nat.mul_one]
      ac_rfl
    · have hmem:p∈qs := (List.mem_cons.mp hp).resolve_left he
      have ht:=ih hmem
      rw [D.termDen_cons p q qs he,D.termNum_cons p q qs he]
      simp only [DummyOrderData.scaledTerm,he,if_false]
      change (D.real q*D.hDen q*D.scaledTerm p qs)*(D.C q*D.termDen qs p)=
        (D.real q*D.termNum qs p)*((D.hDen q*D.C q)*D.den qs)
      calc
        _=(D.real q*D.hDen q*D.C q)*(D.scaledTerm p qs*D.termDen qs p) := by ac_rfl
        _=(D.real q*D.hDen q*D.C q)*(D.termNum qs p*D.den qs) := by rw [ht]
        _=_ := by ac_rfl

theorem DummyOrderData.num_eq_scaled_sum (D : DummyOrderData) (ps : List Nat)
    (hnd : ps.Nodup) : D.num ps=nsum (fun p=>D.scaledTerm p ps) ps := by
  induction ps with
  | nil=>rfl
  | cons q qs ih=>
    have hh:=List.nodup_cons.mp hnd
    have htail : nsum (fun p=>D.scaledTerm p (q::qs)) qs=
        nsum (fun p=>D.real q*D.hDen q*D.scaledTerm p qs) qs := by
      unfold nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have he:p≠q := fun h=>hh.1 (h ▸ hp)
      simp [DummyOrderData.scaledTerm,he]
    rw [nsum_mul_left] at htail
    change D.keyNum q*D.den qs+D.real q*D.hDen q*D.num qs=
      D.scaledTerm q (q::qs)+nsum (fun p=>D.scaledTerm p (q::qs)) qs
    rw [htail,ih hh.2]
    simp [DummyOrderData.scaledTerm]

/-- Canonical normalized conflict data instantiate every ordering
condition, including zero dummy implying zero cap numerator. -/
def CanonicalPriceSeed.orderData {xs : List Class} (S : CanonicalPriceSeed xs) : DummyOrderData where
  hNum := fun p=>min
    (S.L.space.weight p (S.dim p)*prod S.den (clique S.L.support p S.events))
    (coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events))
  hDen := fun p=>coordMass S.L.space p*prod (fun e=>S.den e-S.num e) (clique S.L.support p S.events)
  C := coordMass S.L.space
  dummy := fun p=>S.L.space.weight p (S.dim p)
  hDenPos := fun p=>Nat.mul_pos (S.allCoordMassPos p)
    (prod_pos _ _ (fun e _=>by have h:=S.hnum e; omega))
  CPos := S.allCoordMassPos
  dummyLe := by
    intro p
    change S.weight p (S.dim p)≤nsum (S.weight p) (S.dim p::S.real p)
    exact nsum_term_le _ _ _ (by simp)
  hZero := by
    intro p hp
    simp [hp]

theorem CanonicalPriceSeed.termDen_eq {xs : List Class} (S : CanonicalPriceSeed xs)
    (ps : List Nat) (p : Nat) : S.orderData.termDen ps p=S.chargeDen ps p := rfl

theorem CanonicalPriceSeed.termNum_eq {xs : List Class} (S : CanonicalPriceSeed xs)
    (ps : List Nat) (p : Nat) : S.orderData.termNum ps p=S.chargeNum ps p := rfl

/-- Equality of the order-independent rational recurrence and the
previous product-of-charge-denominators certificate. Both sides are
literal integer numerators multiplied by the other denominator. -/
theorem CanonicalPriceSeed.orderNum_exact {xs : List Class} (S : CanonicalPriceSeed xs)
    (ps : List Nat) (hnd : ps.Nodup) :
    S.orderData.num ps*S.exactK ps=
      nsum (S.exactLoss ps) ps*S.orderData.den ps := by
  have ht : ∀ p∈ps,
      S.orderData.scaledTerm p ps*S.exactK ps=S.exactLoss ps p*S.orderData.den ps := by
    intro p hp
    have h1:=S.orderData.scaledTerm_mul_den ps p hp
    rw [S.termDen_eq,S.termNum_eq] at h1
    have h2:=S.exactLoss_mul_den ps p hp
    apply Nat.eq_of_mul_eq_mul_right (S.chargeDen_pos ps p)
    calc
      _=(S.orderData.scaledTerm p ps*S.chargeDen ps p)*S.exactK ps := by ac_rfl
      _=(S.chargeNum ps p*S.orderData.den ps)*S.exactK ps := by rw [h1]
      _=(S.exactK ps*S.chargeNum ps p)*S.orderData.den ps := by ac_rfl
      _=(S.exactLoss ps p*S.chargeDen ps p)*S.orderData.den ps := by rw [h2]
      _=_ := by ac_rfl
  have hsum : nsum (fun p=>S.orderData.scaledTerm p ps*S.exactK ps) ps=
      nsum (fun p=>S.exactLoss ps p*S.orderData.den ps) ps := by
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    exact ht
  rw [nsum_mul,nsum_mul,←S.orderData.num_eq_scaled_sum ps hnd] at hsum
  exact hsum

theorem CanonicalPriceSeed.strict_iff_orderNum {xs : List Class} (S : CanonicalPriceSeed xs)
    (ps : List Nat) (hnd : ps.Nodup) :
    S.exactStrict ps ↔ S.orderData.num ps<S.orderData.den ps := by
  have he:=S.orderNum_exact ps hnd
  constructor
  · intro h
    have hh:=Nat.mul_lt_mul_of_pos_right h (S.orderData.den_pos ps)
    rw [←he,Nat.mul_comm (S.exactK ps) (S.orderData.den ps)] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  · intro h
    have hh:=Nat.mul_lt_mul_of_pos_right h (S.exactK_pos ps)
    rw [he,Nat.mul_comm (S.orderData.den ps) (S.exactK ps)] at hh
    exact Nat.lt_of_mul_lt_mul_right hh

def CanonicalPriceSeed.optimalOrder {xs : List Class} (S : CanonicalPriceSeed xs) : List Nat :=
  S.orderData.optimalOrder S.coords

theorem CanonicalPriceSeed.optimalOrder_perm {xs : List Class} (S : CanonicalPriceSeed xs) :
    S.optimalOrder.Perm S.coords := S.orderData.optimalOrder_perm _

theorem CanonicalPriceSeed.optimalOrder_nd {xs : List Class} (S : CanonicalPriceSeed xs) :
    S.optimalOrder.Nodup := S.optimalOrder_perm.nodup_iff.mpr S.coordsND

theorem CanonicalPriceSeed.optimalOrder_exact {xs : List Class} (S : CanonicalPriceSeed xs) :
    ∀ p,p∈S.optimalOrder↔p∈S.coords := fun _=>S.optimalOrder_perm.mem_iff

/-- For a fixed actual price seed, existence of any valid strict order
implies that the deterministic sorted order is strict. -/
theorem CanonicalPriceSeed.optimalOrder_strict {xs : List Class} (S : CanonicalPriceSeed xs)
    (ps : List Nat) (hnd : ps.Nodup) (hps : ∀ p,p∈ps↔p∈S.coords)
    (h : S.exactStrict ps) : S.exactStrict S.optimalOrder := by
  have hp := perm_nodup_same_mem S.coords ps S.coordsND hnd (fun p=>(hps p).symm)
  apply (S.strict_iff_orderNum _ S.optimalOrder_nd).mpr
  have hmin:=S.orderData.optimalOrder_minimal S.coords ps hp
  have hh: S.orderData.num ps<S.orderData.den ps := (S.strict_iff_orderNum ps hnd).mp h
  have he:=S.orderData.den_perm S.optimalOrder ps (S.optimalOrder_perm.trans hp)
  change S.orderData.num S.optimalOrder<S.orderData.den S.optimalOrder
  rw [he]
  exact Nat.lt_of_le_of_lt hmin hh

/-- With the order now deterministic, no order witness and no loss
certificate remain. The actual complete event budgets and the single
strict rational sum (in integer form) are still obligations. -/
structure CanonicalPriceSeed.OptimalBudget {xs : List Class} (S : CanonicalPriceSeed xs) where
  eventBudget : ∀ e∈S.events,
    literalEventMass S.L e*S.den e*prod S.den (conflicts (literalConflict S.L) e S.events)≤
      totalMass S.L.space S.L.space.coords*S.num e*
        prod (fun f=>S.den f-S.num f) (conflicts (literalConflict S.L) e S.events)
  strict : S.orderData.num S.optimalOrder<S.orderData.den S.optimalOrder

def CanonicalPriceSeed.OptimalBudget.toExactBudget {xs : List Class}
    {S : CanonicalPriceSeed xs} (B : S.OptimalBudget) : S.ExactBudget :=
  ⟨B.eventBudget,S.optimalOrder,S.optimalOrder_nd,S.optimalOrder_exact,
    (S.strict_iff_orderNum _ S.optimalOrder_nd).mpr B.strict⟩

def CanonicalPriceSeed.ExactBudget.toOptimalBudget {xs : List Class}
    {S : CanonicalPriceSeed xs} (B : S.ExactBudget) : S.OptimalBudget :=
  ⟨B.eventBudget,(S.strict_iff_orderNum _ S.optimalOrder_nd).mp
      (S.optimalOrder_strict B.order B.orderND B.orderExact B.strict)⟩

theorem CanonicalPriceSeed.optimalBudget_iff {xs : List Class} (S : CanonicalPriceSeed xs) :
    Nonempty S.OptimalBudget ↔ Nonempty S.ExactBudget := by
  constructor
  · rintro ⟨B⟩; exact ⟨B.toExactBudget⟩
  · rintro ⟨B⟩; exact ⟨B.toOptimalBudget⟩

def CutOptimalNumericObligation (cut : Nat) : Prop :=
  ∀ xs : List Class, Legal xs →
    ∀ coords inner : List Nat, ExactCutAxes xs cut coords inner →
    ∃ n : Nat,
      (∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) ∧
      ∃ S : CanonicalPriceSeed xs,
        S.coords=coords ∧ S.dim=(fun d=>d) ∧
        S.fixed=innerPointSlots inner n ∧ Nonempty S.OptimalBudget

theorem optimal_cut_iff_exact (cut : Nat) :
    CutOptimalNumericObligation cut ↔ CutExactNumericObligation cut := by
  constructor
  · intro H xs hl coords inner ha
    obtain ⟨n,hn,S,hc,hd,hf,B⟩ := H xs hl coords inner ha
    exact ⟨n,hn,S,hc,hd,hf,S.optimalBudget_iff.mp B⟩
  · intro H xs hl coords inner ha
    obtain ⟨n,hn,S,hc,hd,hf,B⟩ := H xs hl coords inner ha
    exact ⟨n,hn,S,hc,hd,hf,S.optimalBudget_iff.mpr B⟩

theorem original_from_optimal_cut (cut : Nat) (H : CutOptimalNumericObligation cut) :
    ∀ xs : List Class, Legal xs→¬ IntCover xs :=
  original_from_exact_cut cut ((optimal_cut_iff_exact cut).mp H)

#print axioms DummyOrderData.scaledTerm_mul_den
#print axioms DummyOrderData.num_eq_scaled_sum
#print axioms CanonicalPriceSeed.orderData
#print axioms CanonicalPriceSeed.orderNum_exact
#print axioms CanonicalPriceSeed.strict_iff_orderNum
#print axioms CanonicalPriceSeed.optimalOrder_strict
#print axioms CanonicalPriceSeed.optimalBudget_iff
#print axioms original_from_optimal_cut
end EP273.CliqueLLL

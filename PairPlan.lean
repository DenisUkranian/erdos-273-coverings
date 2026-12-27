import BoxPrice
/-! Check completeness and rounding for a two-prime obstruction. -/
namespace EP273.Rotation
open Support
set_option autoImplicit false
set_option maxHeartbeats 3500000

structure Plan where
  left : List Nat
  right : List Nat
  fee : Nat
  pool : List Nat

def supported (q r m : Nat) := ∀ p, prime p → 7<p → p ∣ m → p=q ∨ p=r
def cap (q r : Nat) (c : Plan) := 1000000*(q*r)/c.fee

def witness (q r : Nat) (c : Plan) (m d : Nat) :=
  if d = 0 then decide (m ∈ c.left ∨ m ∈ c.right ∨ m ∈ c.pool)
  else if d < 100 then decide (1 < d ∧ d < m+1 ∧ d ∣ m+1)
  else let p := d-100
       decide (7<p ∧ p≠q ∧ p≠r ∧ p ∣ m) && screen p

theorem witnessOK (q r : Nat) (c : Plan) (m d : Nat) (w : witness q r c m d = true)
    (ok : eligible m) (sp : supported q r m) (u : m ∉ c.left) (v : m ∉ c.right) :
    m ∈ c.pool := by
  unfold witness at w
  split at w
  · exact ((of_decide_eq_true w).resolve_left u).resolve_left v
  split at w
  · obtain ⟨a,b,h⟩ := of_decide_eq_true w
    exact ((Nat.ne_of_lt b) (ok.2.2 d a h)).elim
  · obtain ⟨z,f⟩ := (by simpa only [Bool.and_eq_true] using w : decide (7<d-100 ∧ d-100≠q ∧ d-100≠r ∧ d-100 ∣ m) = true ∧ screen (d-100) = true)
    obtain ⟨a,b,g,h⟩ := of_decide_eq_true z
    have p : prime (d-100) := by
      refine ⟨by omega,?_⟩
      intro n k l
      have e := Nat.le_of_dvd (by omega : 0<d-100) l
      by_cases t : n < d-100
      · have o := of_decide_eq_true (List.all_eq_true.mp f n (List.mem_range.mpr t))
        exact ((o.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd l)).elim
      omega
    exact ((sp _ p a h).elim b g).elim

def scan (q r : Nat) (c : Plan) (s : Nat) : Nat → List Nat → Bool
  | n, [] => decide (cap q r c < s*n)
  | n, d::rest => witness q r c (s*n) d && scan q r c s (n+1) rest

theorem scanOK (q r : Nat) (c : Plan) (s n k : Nat) (ds : List Nat)
    (check : scan q r c s n ds = true) (low : n ≤ k) (high : s*k ≤ cap q r c)
    (ok : eligible (s*k)) (sp : supported q r (s*k)) (u : s*k ∉ c.left) (v : s*k ∉ c.right) :
    s*k ∈ c.pool := by
  induction ds generalizing n with
  | nil =>
    have g := of_decide_eq_true (show decide (cap q r c < s*n) = true from check)
    have := Nat.mul_le_mul_left s low
    omega
  | cons d t ih =>
    obtain ⟨hd,ht⟩ := (by simpa only [scan,Bool.and_eq_true] using check : witness q r c (s*n) d = true ∧ scan q r c s (n+1) t = true)
    rcases Nat.eq_or_lt_of_le low with e|lt
    · subst k
      exact witnessOK q r c _ d hd ok sp u v
    exact ih (n+1) ht lt

def charge (q r i j m : Nat) :=
  (1000000*((if q ∣ m then q else q-i)*(if r ∣ m then r else r-j))+(m-1))/m

def good (q r : Nat) (c : Plan) : Prop :=
  0<c.fee ∧ (∀ m ∈ c.left, q ∣ m ∧ m ∉ c.right) ∧ (∀ m ∈ c.right, r ∣ m) ∧
  (∀ m, eligible m → supported q r m → (q ∣ m ∨ r ∣ m) → m ∉ c.left → m ∉ c.right →
      m ≤ cap q r c → m ∈ c.pool) ∧
  ∀ i j, i ≤ c.left.length → j ≤ c.right.length →
    (30-i-j)*c.fee + wt c.pool (fun m => charge q r i j m - c.fee) <
      50170*((q-i)*(r-j))

def planCheck (q r : Nat) (c : Plan) :=
  (List.range (c.left.length+1)).all fun i =>
    (List.range (c.right.length+1)).all fun j =>
      decide ((30-i-j)*c.fee + wt c.pool (fun m => charge q r i j m - c.fee) <
        50170*((q-i)*(r-j)))

def header (q r : Nat) (c : Plan) :=
  decide (0<c.fee) && c.left.all (fun m => decide (q ∣ m ∧ m ∉ c.right)) &&
    c.right.all (fun m => decide (r ∣ m))

theorem certify (q r : Nat) (c : Plan) (ds es : List Nat)
    (a : header q r c = true) (b : scan q r c q 1 ds = true) (e : scan q r c r 1 es = true)
    (w : planCheck q r c = true) : good q r c := by
  obtain ⟨⟨f,u⟩,v⟩ := show (decide (0<c.fee) = true ∧
    c.left.all (fun m => decide (q ∣ m ∧ m ∉ c.right)) = true) ∧
    c.right.all (fun m => decide (r ∣ m)) = true by simpa only [header,Bool.and_eq_true] using a
  refine ⟨of_decide_eq_true f,fun m h => of_decide_eq_true (List.all_eq_true.mp u m h),
    fun m h => of_decide_eq_true (List.all_eq_true.mp v m h),?_,?_⟩
  · intro m ok sp div x y lt
    have h := ok.1
    rcases div with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact scanOK q r c q 1 k ds b (by cases k <;> simp at h ⊢) lt ok sp x y
    · exact scanOK q r c r 1 k es e (by cases k <;> simp at h ⊢) lt ok sp x y
  · intro i j hi hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp w i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))

end EP273.Rotation

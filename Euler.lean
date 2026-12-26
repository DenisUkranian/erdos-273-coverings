import Period
namespace EP273
set_option maxHeartbeats 1600000

/-- Even numbers all of whose prime factors lie in {2,3,5,7}. -/
def form (a b c d : Nat) := 2^a * (3^b * (5^c * (7^d * 2)))
def smooth (m : Nat) := ∃ a b c d, m = form a b c d
def spread (p : Nat) (s : List Nat) : Nat → List Nat
  | 0 => s
  | k+1 => s ++ (spread p s k).map (fun x => p*x)

def rect7 (k : Nat) : List Nat :=
  spread 2 (spread 3 (spread 5 (spread 7 [2] k) k) k) k

theorem spreadMem {p x i k : Nat} {s : List Nat} (hi : i≤k) (hx : x ∈ s) :
    p^i*x ∈ spread p s k := by
  induction k generalizing i with
  | zero => have : i=0 := by omega
            simp [this,spread,hx]
  | succ k ih =>
    rw [spread]
    cases i with
    | zero => simp [hx]
    | succ i =>
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨p^i*x, ih (by omega), by rw [Nat.pow_succ]; ac_rfl⟩

theorem fitAll (l : List Nat) (h : ∀ m ∈ l, smooth m) :
    ∃ j, ∀ k, j ≤ k → ∀ m ∈ l, m ∈ rect7 k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨a,b,c,d,e⟩ := h x (by simp)
    obtain ⟨j,hj⟩ := ih (fun m hm => h m (by simp [hm]))
    refine ⟨j+a+b+c+d,?_⟩
    intro k hk m hm
    rcases List.mem_cons.mp hm with rfl|h'
    · rw [e]
      unfold rect7 form
      apply spreadMem (by omega)
      apply spreadMem (by omega)
      apply spreadMem (by omega)
      exact spreadMem (by omega) (by simp)
    · exact hj k (by omega) m h'

theorem scaleWt (n p : Nat) (s : List Nat) :
    p * wt (s.map fun x => p*x) (fee n) ≤ wt s (fee n) := by
  induction s with
  | nil => simp [wt]
  | cons x s ih =>
    rw [List.map_cons,wt,wt,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    unfold fee
    rw [Nat.mul_comm p x,← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _

theorem grow (p : Nat) (s : List Nat) (k : Nat) :
    ∃ r, spread p s (k+1) = spread p s k ++ r := by
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨r,e⟩ := ih
    refine ⟨r.map (fun x => p*x),?_⟩
    conv => lhs; rw [spread,e,List.map_append]
    conv => rhs; rw [spread,List.append_assoc]

theorem geometric (n p : Nat) (s : List Nat) (k : Nat) :
    p * wt (spread p s k) (fee n) ≤ p * wt s (fee n) + wt (spread p s k) (fee n) := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    have hb := scaleWt n p (spread p s k)
    have ht : wt (spread p s k) (fee n) ≤ wt (spread p s (k+1)) (fee n) := by
      obtain ⟨r,e⟩ := grow p s k
      rw [e,wtApp]; omega
    conv => lhs; arg 2; rw [spread,wtApp]
    rw [Nat.mul_add]
    omega

theorem euler (n k : Nat) : 16 * wt (rect7 k) (fee n) ≤ 35*n := by
  have h7 := geometric n 7 [2] k
  have h5 := geometric n 5 (spread 7 [2] k) k
  have h3 := geometric n 3 (spread 5 (spread 7 [2] k) k) k
  have h2 := geometric n 2 (spread 3 (spread 5 (spread 7 [2] k) k) k) k
  have h0 : wt [2] (fee n) = n/2 := by simp [wt,fee]
  unfold rect7
  omega

theorem smoothWt (l : List Nat) (n : Nat) (nd : l.Nodup) (h : ∀ m ∈ l, smooth m) :
    16 * wt l (fee n) ≤ 35*n := by
  obtain ⟨k,hk⟩ := fitAll l h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (wtSub _ _ _ nd (hk k (Nat.le_refl _)))) (euler n k)
end EP273

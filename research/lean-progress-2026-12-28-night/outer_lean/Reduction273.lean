import Std

/-! Exact elementary finite-cover reduction for EP273, independent of Mathlib.
No numerical covering bounds are assumed in the theorems of this file.
-/
namespace EP273.Reduction
set_option autoImplicit false

/-- Elementary primality predicate, no external axiom. -/
def PrimeN (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Allowed (m : Nat) : Prop := ∃ p, PrimeN p ∧ 5 ≤ p ∧ m + 1 = p

structure Class where
  modulus : Nat
  residue : Nat
  deriving DecidableEq, Repr

def Hits (a : Class) (x : Nat) : Prop := x % a.modulus = a.residue % a.modulus

def HitsInt (a : Class) (x : Int) : Prop := x % (Int.ofNat a.modulus) = Int.ofNat (a.residue % a.modulus)

def NatCover (xs : List Class) : Prop := ∀ x : Nat, ∃ a ∈ xs, Hits a x

def IntCover (xs : List Class) : Prop := ∀ x : Int, ∃ a ∈ xs, HitsInt a x

def UniqueModuli (xs : List Class) : Prop := (xs.map Class.modulus).Nodup

def Legal (xs : List Class) : Prop := UniqueModuli xs ∧ ∀ a ∈ xs, Allowed a.modulus

/-- The p≥5 convention forces even modulus at least four. -/
theorem allowed_even (m : Nat) (h : Allowed m) : ∃ n, 2 ≤ n ∧ m = 2*n := by
  obtain ⟨p, hp, hp5, hm⟩ := h
  have hn : ¬ 2 ∣ p := by
    intro h2
    rcases hp.2 2 h2 with hh | hh <;> omega
  have hm2 : p % 2 ≠ 0 := by
    intro h0
    exact hn (Nat.dvd_of_mod_eq_zero h0)
  have hpmod : p % 2 = 1 := by
    have hh := Nat.mod_lt p (by omega : 0 < 2)
    omega
  have hd := Nat.mod_add_div p 2
  refine ⟨p/2, ?_, ?_⟩ <;> omega

theorem allowed_pos (m : Nat) (h : Allowed m) : 0 < m := by
  obtain ⟨n, hn, hm⟩ := allowed_even m h
  omega

/-- Restriction of an integer covering to nonnegative integers. -/
theorem int_to_nat_cover (xs : List Class) (h : IntCover xs) : NatCover xs := by
  intro x
  obtain ⟨a, ha, hhit⟩ := h (Int.ofNat x)
  refine ⟨a, ha, ?_⟩
  unfold Hits at *
  unfold HitsInt at hhit
  change (↑x : Int) % ↑a.modulus = ↑(a.residue % a.modulus) at hhit
  rw [← Int.ofNat_emod] at hhit
  exact Int.ofNat_inj.mp hhit

/-- A common positive period, here the product, suffices without any lcm assumption. -/
def period : List Class → Nat
  | [] => 1
  | a :: xs => a.modulus * period xs

theorem period_pos (xs : List Class) (h : ∀ a ∈ xs, 0 < a.modulus) : 0 < period xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [period]
    exact Nat.mul_pos (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem modulus_dvd_period (xs : List Class) (a : Class) (ha : a ∈ xs) : a.modulus ∣ period xs := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem hits_period (xs : List Class) (a : Class) (ha : a ∈ xs) (x : Nat) :
    Hits a (x % period xs) ↔ Hits a x := by
  simp only [Hits, Nat.mod_mod_of_dvd x (modulus_dvd_period xs a ha)]

def PeriodCover (xs : List Class) : Prop := ∀ x : Nat, x < period xs → ∃ a ∈ xs, Hits a x

theorem nat_cover_iff_period (xs : List Class) (hp : 0 < period xs) : NatCover xs ↔ PeriodCover xs := by
  constructor
  · intro h x _; exact h x
  · intro h x
    obtain ⟨a, ha, hh⟩ := h (x % period xs) (Nat.mod_lt x hp)
    exact ⟨a, ha, (hits_period xs a ha x).mp hh⟩

theorem period_to_int_cover (xs : List Class) (hp : 0 < period xs) (h : PeriodCover xs) : IntCover xs := by
  intro x
  let L : Int := Int.ofNat (period xs)
  have hL : 0 < L := by
    change (0 : Int) < ↑(period xs)
    exact Int.ofNat_lt.mpr hp
  have hn : 0 ≤ x % L := Int.emod_nonneg x (by omega)
  have ht : (x % L).toNat < period xs := (Int.toNat_lt hn).2 (Int.emod_lt_of_pos x hL)
  obtain ⟨a, ha, hh⟩ := h (x % L).toNat ht
  refine ⟨a, ha, ?_⟩
  unfold HitsInt
  have hd : (↑a.modulus : Int) ∣ L := Int.ofNat_dvd.mpr (modulus_dvd_period xs a ha)
  have hh' := congrArg Int.ofNat hh
  change (↑((x % L).toNat % a.modulus) : Int) = ↑(a.residue % a.modulus) at hh'
  rw [Int.ofNat_emod, Int.toNat_of_nonneg hn, Int.emod_emod_of_dvd x hd] at hh'
  exact hh'

theorem int_cover_iff_period (xs : List Class) (hp : 0 < period xs) : IntCover xs ↔ PeriodCover xs := by
  exact ⟨fun h => (nat_cover_iff_period xs hp).mp (int_to_nat_cover xs h), period_to_int_cover xs hp⟩

/-- Exact identity on the two parity fibers. -/
theorem mod_double (n y b : Nat) (hn : 0 < n) (hb : b < 2) :
    (2*y+b) % (2*n) = 2*(y%n)+b := by
  have hy := Nat.mod_add_div y n
  have hlt : 2*(y%n)+b < 2*n := by
    have := Nat.mod_lt y hn
    omega
  calc
    (2*y+b) % (2*n) = (2*(y%n)+b+(2*n)*(y/n)) % (2*n) := by
      congr 1
      rw [Nat.mul_assoc]
      omega
    _ = (2*(y%n)+b) % (2*n) := Nat.add_mul_mod_self_left _ _ _
    _ = 2*(y%n)+b := Nat.mod_eq_of_lt hlt

theorem parity_hit_iff (n r y b : Nat) (hn : 0 < n) (hb : b < 2) :
    (2*y+b)%(2*n) = r%(2*n) ↔ b = r%2 ∧ y%n = (r/2)%n := by
  have hr : r = 2*(r/2)+r%2 := by
    have := Nat.mod_add_div r 2
    omega
  have hbr : r%2 < 2 := Nat.mod_lt _ (by omega)
  rw [mod_double n y b hn hb]
  have hh : r%(2*n) = 2*((r/2)%n)+r%2 := by
    calc
      r%(2*n) = (2*(r/2)+r%2)%(2*n) := congrArg (fun x : Nat => x%(2*n)) hr
      _ = 2*((r/2)%n)+r%2 := mod_double n (r/2) (r%2) hn hbr
  rw [hh]
  omega

/-- The two disjoint half-cover families, represented by predicates on the original list. -/
def HalfCover (xs : List Class) (b : Nat) : Prop :=
  ∀ y : Nat, ∃ a ∈ xs, a.residue % 2 = b ∧ y % (a.modulus/2) = (a.residue/2) % (a.modulus/2)

theorem nat_cover_iff_halves (xs : List Class) (h : ∀ a ∈ xs, ∃ n, 0<n ∧ a.modulus=2*n) :
    NatCover xs ↔ (HalfCover xs 0 ∧ HalfCover xs 1) := by
  constructor
  · intro hc
    have one (b : Nat) (hb : b < 2) : HalfCover xs b := by
      intro y
      obtain ⟨a, ha, hh⟩ := hc (2*y+b)
      obtain ⟨n, hn, hm⟩ := h a ha
      unfold Hits at hh
      rw [hm] at hh
      obtain ⟨hp, hy⟩ := (parity_hit_iff n a.residue y b hn hb).mp hh
      refine ⟨a, ha, hp.symm, ?_⟩
      rw [hm, Nat.mul_div_cancel_left n (by omega : 0<2)]
      exact hy
    exact ⟨one 0 (by decide), one 1 (by decide)⟩
  · rintro ⟨h0,h1⟩ x
    let b := x%2
    let y := x/2
    have hb : b < 2 := Nat.mod_lt x (by omega)
    have hhalf : HalfCover xs b := by
      have hb' : b=0 ∨ b=1 := by omega
      rcases hb' with h | h
      · simpa [h] using h0
      · simpa [h] using h1
    obtain ⟨a, ha, hp, hy⟩ := hhalf y
    obtain ⟨n, hn, hm⟩ := h a ha
    rw [hm, Nat.mul_div_cancel_left n (by omega : 0<2)] at hy
    refine ⟨a, ha, ?_⟩
    have hh := (parity_hit_iff n a.residue y b hn hb).mpr ⟨hp.symm,hy⟩
    have hx : x=2*y+b := by
      dsimp [b,y]; have := Nat.mod_add_div x 2; omega
    simpa only [Hits, hm, hx] using hh

/-- Distinct original moduli imply the two parity-restricted reduced modulus pools are disjoint. -/
theorem half_moduli_disjoint (m n r s : Nat) (hm : m%2=0) (hn : n%2=0)
    (huniq : m=n → r=s) (hr : r%2=0) (hs : s%2=1) : m/2 ≠ n/2 := by
  intro h
  have hm' := Nat.mod_add_div m 2
  have hn' := Nat.mod_add_div n 2
  have he : m=n := by omega
  have := huniq he
  omega

end EP273.Reduction

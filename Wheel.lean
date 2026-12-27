import Potential
namespace EP273.Gap
set_option maxRecDepth 4000
set_option maxHeartbeats 16000000

def residues (m : Nat) := (List.range m).filter (fun n => decide (n.gcd m = 1))

/-- The CRT coefficients are respectively 1,0 and 0,1 modulo 210,143. -/
def units := (box (residues 210) (residues 143)).map
  (fun z => (6721*z.1 + 23310*z.2)%30030)

theorem wheelCount : units.length = 5760 := by
  have a : (residues 210).length = 48 := by decide +kernel
  have b : (residues 143).length = 120 := by decide +kernel
  rw [units,List.length_map,lenBox,a,b]

theorem wheelUnit (p : Nat) (hp : prime p) (h : 20000000<p) :
    p%30030 ∈ units := by
  have mem (m : Nat) (pos : 0<m) (sm : m<p) : p%m ∈ residues m := by
    have e : Nat.gcd m p = 1 := by
      have z := Nat.gcd_pos_of_pos_left p pos
      by_cases w : 1 < Nat.gcd m p
      · have g := hp.2 _ w (Nat.gcd_dvd_right _ _)
        have y := Nat.le_of_dvd pos (Nat.gcd_dvd_left m p)
        omega
      · omega
    rw [Nat.gcd_rec] at e
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ pos),decide_eq_true e⟩
  apply List.mem_map.mpr
  refine ⟨(p%210,p%143),inBox.mpr ⟨mem _ (by decide) (by omega),mem _ (by decide) (by omega)⟩,?_⟩
  have eq : 6721*(p%210) + 23310*(p%143) + 30030*(47*(p/210)+111*(p/143))
      = p + 30030*p := by omega
  have v := congrArg (fun z => z%30030) eq
  dsimp only at v
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at v
  exact v

/-- A list of distinct previous tail primes forces a linearly growing denominator. -/
theorem spacingAfter (N : Nat) (largeN : 20000000 ≤ N) (q : Nat) (hq : N<q) (s : List Nat) (nd : s.Nodup)
    (hs : ∀ p ∈ s, prime p ∧ N<p ∧ p<q) :
    (N-30030)+5*s.length ≤ q-1 := by
  let i := fun p : Nat => (p-N)/30030
  let k := i q + 1
  let candidates := (box (List.range k) units).map
    (fun z => N + z.1*30030 + (z.2 + 30030 - N%30030)%30030)
  have sub : s ⊆ candidates := by
    intro p hp
    obtain ⟨primeP,big,lt⟩ := hs p hp
    have blk : i p < k := by unfold k i; omega
    apply List.mem_map.mpr
    exact ⟨(i p,p%30030),inBox.mpr ⟨List.mem_range.mpr blk,wheelUnit p primeP (Nat.lt_of_le_of_lt largeN big)⟩,
      by dsimp [i]; omega⟩
  have n := lenSub s candidates nd sub
  simp only [candidates,List.length_map,lenBox,List.length_range,wheelCount] at n
  unfold k i at n
  omega

theorem spacing (q : Nat) (hq : 20000000<q) (s : List Nat) (nd : s.Nodup)
    (hs : ∀ p ∈ s, prime p ∧ 20000000<p ∧ p<q) :
    (20000000-30030)+5*s.length ≤ q-1 :=
  spacingAfter 20000000 (Nat.le_refl _) q hq s nd hs

end EP273.Gap

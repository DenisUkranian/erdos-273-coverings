import Potential
namespace EP273.Gap
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
def units := (List.range 30030).filter (fun n => decide (n.gcd 30030=1))
theorem wheelCount : units.length = 5760 := by decide +kernel

set_option maxRecDepth 4000

theorem wheelUnit (p : Nat) (hp : prime p) (h : 20000000<p) :
    p%30030 ∈ units := by
  have e : Nat.gcd 30030 p = 1 := by
    have z := Nat.gcd_pos_of_pos_left p (m:=30030) (by decide)
    by_cases w : 1 < Nat.gcd 30030 p
    · have g := hp.2 _ w (Nat.gcd_dvd_right _ _)
      have y := Nat.le_of_dvd (by decide : 0<30030) (Nat.gcd_dvd_left 30030 p)
      omega
    · omega
  rw [Nat.gcd_rec] at e
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),decide_eq_true e⟩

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

import Necessary
namespace EP273

def coversZ (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ x : Int, ∃ m ∈ l, x % (m : Int) = a m % (m : Int)

theorem restrictNat (a : Nat → Int) (l : List Nat) (cv : coversZ a l) :
    covers (fun m => (a m % (m : Int)).toNat) l := by
  intro x
  obtain ⟨m,hm,e⟩ := cv (x : Int)
  refine ⟨m,hm,?_⟩
  change x % m = (a m % (m : Int)).toNat % m
  rw [← e]
  have f : ((x : Int) % (m : Int)).toNat = x % m := by rfl
  rw [f,Nat.mod_mod]

theorem noCoverZ (l : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) : ¬ coversZ a l :=
  fun cv => noCoverSeven l _ nd ok (restrictNat a l cv)

theorem necessaryZ (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (hb : 0<b) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : coversZ a (l ++ extra)) : size b < 300 * wt extra (fee (size b)) :=
  necessary l extra _ nd ok pos b hb div (restrictNat a _ cv)
end EP273

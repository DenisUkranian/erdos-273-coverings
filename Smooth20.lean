import Cover22
import SideValid
/-! A uniform lower bound on the density missed by the 7-smooth moduli.
The two gains use different parts of the counting inequality. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def slack20 (A B C D E U : Bool) :=
  if !A && !B && !C && D && E && !U then 12 else 0

def l20 (a : RS) (U : Bool) :=
  slack20 (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2)
    (flag (a 6) (a 12) 2) (flag (a 6) (a 18) 2) U

def g20 (a : RS) (U : Bool) :=
  sideGain (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2) U

theorem table20 (a : RS) (U : Bool) :
    16274455875000 ≤ ((award (price a)+l20 a U+revisedCost a)*10000000+
        refinedGain a)*945 + g20 a U*10000000 := by
  have check : ∀ A B C D E V : Bool,
      16274455875000 ≤ ((award (rates A B C D E)+slack20 A B C D E V+
        revised A B C D E)*10000000+refinedBonus A B C D)*945 +
        sideGain A B C V*10000000 := by decide +kernel
  apply check

theorem first20 (a : RS) (U : Bool) (cover : occupied a → U = true) (h : Nat) :
    (award (price a)+l20 a U)*h ≤ (alive a h).length := by
  unfold l20 slack20
  split
  · rename_i z
    simp [flag] at z
    apply vacant
    · exact ⟨z.1.1.1.1.1,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2,z.1.2⟩
    intro ho
    have e := cover ho
    simp [e] at z
  simpa using periodCount a h

def group20 := sideList ++ newSet

theorem sep20 (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size (945*b)) (sep : a 6%6 ≠ a 18%6) :
    88506643 * size (945*b) ≤ 1764000000 * missed a l (size (945*b)) := by
  classical
  let z := shift a
  let U := decide (occupied z)
  let h := b*10000000
  have m : (945*b)*10000000 = 945*h := Nat.mul_assoc _ _ _
  have stable : ∀ j ∈ group20, shift a j = a j := by
    intro j hj
    have t := of_decide_eq_true (List.all_eq_true.mp
        (show group20.all (fun x => decide (x ≠ 12 ∧ x ≠ 16)) = true from by decide) j hj)
    simp [shift,t]
  have q : z 4%4 ≠ z 16%4 := by simp [z,shift]; split <;> omega
  have head := first20 z U (fun v => decide_eq_true v) (945*h)
  have add := sideBound z h q U (fun v => of_decide_eq_true v)
  change g20 z U*h + _ ≤ _ at add
  have prev := savings22 a (945*b) sep
  unfold size at prev
  rw [m] at prev
  have pay : g20 z U*h + (revisedCost a*(945*h)+refinedGain a*(945*b)) +
      wt group20 (fun j => (used z (945*h) j).length) ≤
      wt group20 (fee (5040*(945*h))) := by
    unfold group20 z at *
    rw [wtApp,wtApp]
    omega
  unfold size at div
  rw [m] at div
  have c := chargeFlexFrom group20 l a (945*h) _ _ head stable pay
    (fun j hj => Nat.lt_of_lt_of_le (by decide : 0<4) (ok j hj).1.1) div
  have allOK (j : Nat) (hj : j ∈ group20) : smooth j ∧ outside j := by
    rcases List.mem_append.mp hj with k|k
    · exact sideListOK j k
    exact newSetOK j k
  obtain ⟨n,v⟩ := padFlex group20 l (by decide) allOK nd ok
  have t := tailBound _ (5040*(945*b)) n v
  rw [Nat.mul_assoc 5040 (945*b) 10000000,m] at t
  have e : revisedCost z = revisedCost a ∧ refinedGain z = refinedGain a := by
    have eq (j : Nat) : flag (z 6) (z j) 2 = flag (a 6) (a j) 2 := by
      simp only [z,flag,shift]
      split <;> split <;> simp <;> omega
    simp only [revisedCost,refinedGain,eq,and_self]
  have score := Nat.mul_le_mul_right b (table20 z U)
  rw [e.1,e.2] at score
  unfold size
  rw [m]
  unfold h at c t ⊢
  have total : 16274455875000*b ≤
      (award (price z)+l20 z U)*(945*(b*10000000)) +
      (g20 z U*(b*10000000)+(revisedCost a*(945*(b*10000000))+
      refinedGain a*(945*b))) := by
    apply Nat.le_trans score
    simp only [Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)
  omega

theorem density20 (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size (945*b)) :
    88506643 * size (945*b) ≤ 1764000000 * missed a l (size (945*b)) := by
  have n : (pad6 l).Nodup := by
    unfold pad6
    split
    · exact nd
    · exact List.nodup_cons.mpr ⟨by assumption,nd⟩
  have incl (m : Nat) (hm : m ∈ pad6 l) : m = 6 ∨ m ∈ l := by
    unfold pad6 at hm
    split at hm
    · exact .inr hm
    exact List.mem_cons.mp hm
  have good (m : Nat) (hm : m ∈ pad6 l) : eligible m ∧ smooth m := by
    rcases incl m hm with rfl|u
    · exact ⟨Profiles.valid 6 (by decide),⟨0,1,0,0,rfl⟩⟩
    exact ok m u
  have divides (m : Nat) (hm : m ∈ pad6 l) : m ∣ size (945*b) := by
    rcases incl m hm with rfl|u
    · exact Nat.dvd_trans (by decide : 6 ∣ 5040) (Nat.dvd_mul_right _ _)
    exact div m u
  exact Nat.le_trans (sep20 (pad6 l) (move18 a) n good b divides (separate18 a))
    (Nat.mul_le_mul_left _ (less18 a l _))

theorem reciprocal20 (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (div : ∀ m ∈ l ++ extra, m ∣ size (945*b))
    (cv : coversZ a (l ++ extra)) : 88506643 * size (945*b) ≤ 1764000000 * wt extra (fee (size (945*b))) := by
  let r : RS := fun m => (a m % (m : Int)).toNat
  have h := density20 l r nd ok b (fun m hm => div m (List.mem_append_left _ hm))
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  apply unionFee r _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := restrictNat a _ cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩

theorem strict20 (l more : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ more, 0<m)
    (b : Nat) (pb : 0<b) (div : ∀ m ∈ l ++ more, m ∣ size (945*b))
    (cv : coversZ a (l ++ more)) : size (945*b) < 20 * wt more (fee (size (945*b))) := by
  have h := reciprocal20 l more a nd ok pos b div cv
  have z : 0<size (945*b) := by unfold size; omega
  omega

end EP273.RowProof

import Integers
import Incidence

namespace EP273.Marriage
set_option maxHeartbeats 2500000

theorem shrink (a : RS) (l : List Nat) (cv : covers a l) (nd : l.Nodup) :
    ∃ s : List Nat, s ⊆ l ∧ s.Nodup ∧ covers a s ∧ essential a s := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases irr : essential a l
    · exact ⟨l,fun _ h => h,nd,cv,irr⟩
    unfold essential at irr
    simp only [Classical.not_forall,not_exists,not_imp] at irr
    obtain ⟨m,hm,red⟩ := irr
    let t := apart l [m]
    have st : t ⊆ l := fun _ h => (memApart.mp h).1
    have c : covers a t := by
      intro x
      obtain ⟨k,hk,e,g⟩ := red x
      exact ⟨k,memApart.mpr ⟨hk,by simp [g]⟩,e⟩
    have lt : t.length < n := by
      have sb : t.Sublist l := List.filter_sublist
      have le := sb.length_le
      have diff : t ≠ l := by
        intro eq
        have h : m ∈ t := eq.symm ▸ hm
        exact (memApart.mp h).2 (by simp)
      have ne : t.length ≠ l.length := fun z => diff (sb.eq_of_length z)
      omega
    obtain ⟨s,g,k,w,u⟩ := ih _ lt t c (nd.sublist List.filter_sublist) rfl
    exact ⟨s,fun _ h => st (g h),k,w,u⟩

def irredZ (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ m ∈ l, ∃ x : Int, ∀ k ∈ l, x%(k:Int) = a k%(k:Int) → k=m

theorem incidenceZ (a : Nat → Int) (mods ps : List Nat) (cv : coversZ a mods)
    (irr : irredZ a mods) (nm : mods.Nodup) (np : ps.Nodup) (pos : 0<ps.length)
    (pr : ∀ p ∈ ps, prime p) (active : ∀ p ∈ ps, ∃ m ∈ mods, p ∣ m)
    (positive : ∀ m ∈ mods, 0<m) :
    wt ps (fun p => p-1) < (near divides (copies ps) mods).length := by
  apply incidence _ _ _ (restrictNat a mods cv) _ nm np pos pr active
  intro m hm
  obtain ⟨x,hx⟩ := irr m hm
  obtain ⟨b,hb,h⟩ := shared mods positive
  refine ⟨(x%(b:Int)).toNat,?_⟩
  intro k hk hit
  apply hx k hk
  have kb : (k:Int) ∣ (b:Int) := by
    obtain ⟨t,ht⟩ := h k hk
    exact ⟨(t:Int),by rw [ht];simp⟩
  have pk := positive k hk
  have rem : (a k% (k:Int)).toNat % k = (a k% (k:Int)).toNat := by
    have g := Int.emod_lt_of_pos (a k) (by omega : 0<(k:Int))
    exact Nat.mod_eq_of_lt (by omega)
  rw [rem] at hit
  have eq : ((x%(b:Int)).toNat:Int)%(k:Int) = ((a k%(k:Int)).toNat:Int) :=
    congrArg Int.ofNat hit
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b:Int) ≠ 0)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (k:Int) ≠ 0)),
      Int.emod_emod_of_dvd _ kb] at eq
  exact eq
end EP273.Marriage

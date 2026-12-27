import Weighted
/-! A single set of charges works for every retained subfamily.
The priority can be the branch order and need not agree with the sizes. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

def avoidsRetained (a : RS) (selected retained : List Nat) (x : Nat) :=
  away a retained x && !(away a selected x)

theorem earliest (a : RS) (x : Nat) (s : List Nat) (rank : Nat → Nat)
    (hit : ∃ m ∈ s, x%m=a m%m) :
    ∃ m ∈ s, x%m=a m%m ∧ ∀ n ∈ s, x%n=a n%n → rank m ≤ rank n := by
  induction s with
  | nil => simp at hit
  | cons m s ih =>
    by_cases z : ∃ n ∈ s, x%n=a n%n
    · obtain ⟨n,hn,eq,low⟩ := ih z
      by_cases g : x%m=a m%m ∧ rank m<rank n
      · refine ⟨m,by simp,g.1,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with rfl|h
        · exact Nat.le_refl _
        exact Nat.le_trans (Nat.le_of_lt g.2) (low _ h e)
      · refine ⟨n,List.mem_cons_of_mem _ hn,eq,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with rfl|h
        · exact Nat.le_of_not_gt (fun v => g ⟨e,v⟩)
        exact low _ h e
    · obtain ⟨n,hn,eq⟩ := hit
      rcases List.mem_cons.mp hn with rfl|h
      · refine ⟨n,by simp,eq,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with rfl|b
        · exact Nat.le_refl _
        exact (z ⟨j,b,e⟩).elim
      exact (z ⟨n,h,eq⟩).elim

/-- The capacities on the right are computed before choosing J. Each
predecessor may belong to J or its complement. -/
theorem allRetentions (a : RS) (A selected J rest : List Nat)
    (before : Nat → List Nat) (rank price : Nat → Nat)
    (order : ∀ m ∈ selected, ∀ n ∈ before m, n ∈ selected ∧ rank n < rank m)
    (split : ∀ m ∈ selected, m ∈ J ∨ m ∈ rest) :
    wt (A.filter (avoidsRetained a selected J)) price ≤
      wt rest (capAt a A before price) := by
  unfold capAt
  rw [←wtSwap A rest (chargeAt a before price), ←wtIndicator]
  apply wtMono
  intro x _
  split
  · rename_i h
    obtain ⟨hx,hn⟩ := Bool.and_eq_true_iff.mp h
    have hit : ∃ m ∈ selected, x%m=a m%m := by
      apply Classical.byContradiction
      intro miss
      have e : away a selected x = true :=
        List.all_eq_true.mpr (fun m hm => decide_eq_true (fun eq => miss ⟨m,hm,eq⟩))
      simp [e] at hn
    obtain ⟨m,hm,eq,lo⟩ := earliest a x selected rank hit
    have active : m ∈ rest := (split m hm).resolve_left (fun v =>
      (of_decide_eq_true (List.all_eq_true.mp hx m v)) eq)
    have free : away a (before m) x = true := by
      apply List.all_eq_true.mpr
      intro n v
      obtain ⟨mem,lt⟩ := order m hm n v
      exact decide_eq_true (fun w => Nat.not_le_of_lt lt (lo _ mem w))
    have r := wtSingle rest (chargeAt a before price x) m active
    rwa [show chargeAt a before price x m = price x from if_pos ⟨eq,free⟩] at r
  · exact Nat.zero_le _

theorem suffixTest (a : RS) (A selected J rest : List Nat)
    (before : Nat → List Nat) (rank price upper : Nat → Nat) (d : Nat)
    (order : ∀ m ∈ selected, ∀ n ∈ before m, n ∈ selected ∧ rank n < rank m)
    (split : ∀ m ∈ selected, m ∈ J ∨ m ∈ rest)
    (cap : ∀ m ∈ rest, capAt a A before price m ≤ upper m)
    (lower : d < wt (A.filter (avoidsRetained a selected J)) price) :
    d < wt rest upper :=
  Nat.lt_of_lt_of_le lower (Nat.le_trans
    (allRetentions a A selected J rest before rank price order split) (wtMono _ _ _ cap))

end EP273.Distortion

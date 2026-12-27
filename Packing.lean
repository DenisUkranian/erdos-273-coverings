import Fibre
/-! A weighted obstruction for every choice of retained and omitted
classes. At a given root a label can be charged only when no selected
predecessor in its designated list already covers the root. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem firstHit (a : RS) (x : Nat) (s : List Nat)
    (hit : ∃ m ∈ s, x%m=a m%m) :
    ∃ m ∈ s, x%m=a m%m ∧ ∀ n ∈ s, x%n=a n%n → m ≤ n := by
  induction s with
  | nil => simp at hit
  | cons m s ih =>
    by_cases z : ∃ n ∈ s, x%n=a n%n
    · obtain ⟨n,hn,eq,low⟩ := ih z
      by_cases g : x%m=a m%m ∧ m<n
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

def chargeAt (a : RS) (before : Nat → List Nat) (price : Nat → Nat) (x m : Nat) :=
  if x%m=a m%m ∧ away a (before m) x then price x else 0

def capAt (a : RS) (A : List Nat) (before : Nat → List Nat) (price : Nat → Nat)
    (m : Nat) := wt A (fun x => chargeAt a before price x m)

theorem countAt (a : RS) (A s : List Nat) (before : Nat → List Nat)
    (price : Nat → Nat) (order : ∀ m ∈ s, ∀ n ∈ before m, n ∈ s ∧ n<m)
    (fill : ∀ x ∈ A, ∃ m ∈ s, x%m=a m%m) :
    wt A price ≤ wt s (capAt a A before price) := by
  unfold capAt
  rw [← wtSwap A s (chargeAt a before price)]
  apply wtMono
  intro x hx
  obtain ⟨m,hm,eq,lo⟩ := firstHit a x s (fill _ hx)
  have z : away a (before m) x = true := by
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨inS,lt⟩ := order m hm n hn
    exact decide_eq_true (fun e => Nat.not_le_of_lt lt (lo _ inS e))
  have h := wtSingle s (chargeAt a before price x) m hm
  rwa [show chargeAt a before price x m = price x from if_pos ⟨eq,z⟩] at h

/-- The candidate list need only include moduli whose capacity exceeds
the threshold. This allows an infinite supply of larger moduli. -/
theorem cutoff (s pool : List Nat) (f c : Nat → Nat) (r : Nat)
    (nd : s.Nodup) (high : ∀ m ∈ s, r < f m → m ∈ pool ∧ f m ≤ c m) :
    wt s f ≤ s.length*r + wt pool (fun m => c m-r) := by
  let g := fun m => c m-r
  let v := s.filter (fun m => decide (r<f m))
  have h : wt s f ≤ s.length*r + wt v g := by
    unfold v
    induction s with
    | nil => simp [wt]
    | cons m s ih =>
      have b := ih (List.nodup_cons.mp nd).2 (fun j hj => high j (List.mem_cons_of_mem _ hj))
      simp only [wt,List.length_cons,Nat.add_mul,Nat.one_mul,List.filter_cons]
      split
      · rename_i z
        have d := (high m (by simp) (of_decide_eq_true z)).2
        rw [wt]
        unfold g at *
        omega
      · rename_i z
        have d : ¬r<f m := fun t => z (decide_eq_true t)
        omega
  apply Nat.le_trans h
  apply Nat.add_le_add_left
  apply wtSub g v pool (nd.sublist List.filter_sublist)
  intro m hm
  obtain ⟨mem,t⟩ := List.mem_filter.mp hm
  exact (high m mem (of_decide_eq_true t)).1

theorem packing (a : RS) (head s pool : List Nat) (L : Nat) (t : List Step)
    (before : Nat → List Nat) (price c : Nat → Nat) (r : Nat)
    (lp : 0<L) (dv : ∀ m ∈ head ++ s, m ∣ L) (ok : legal L t)
    (nd : s.Nodup) (cv : covers a ((head ++ s) ++ labels t))
    (order : ∀ m ∈ s, ∀ n ∈ before m, n ∈ s ∧ n<m)
    (high : let f := capAt a (target a head L t) before price
            ∀ m ∈ s, r < f m → m ∈ pool ∧ f m ≤ c m) :
    wt (target a head L t) price ≤ s.length*r + wt pool (fun m => c m-r) := by
  exact Nat.le_trans (countAt _ _ _ _ _ order ((targetIff a head s L t lp dv ok).mp cv))
    (cutoff _ pool _ c r nd high)

end EP273.Distortion

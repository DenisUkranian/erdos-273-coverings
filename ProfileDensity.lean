import FourSavings

namespace EP273.RowProof
set_option maxHeartbeats 6000000
set_option autoImplicit false

/-- Move only classes already hidden by the class modulo 4. -/
def shift (a : RS) (m : Nat) :=
  if (m=12 ∨ m=16) ∧ a 4%4=a m%4 then a m+2 else a m

theorem keeps (a : RS) : price (shift a) = price a ∧ credit (shift a) = credit a := by
  have f (m : Nat) : flag (shift a 6) (shift a m) 2 = flag (a 6) (a m) 2 := by
    simp only [flag,shift]
    split <;> split <;> simp <;> omega
  simp only [price,credit,f,and_self]

theorem protects (a : RS) (x : Nat) (hx : clear (shift a) x = true) (m : Nat)
    (hm : m ∈ headMods) : x%m ≠ a m%m := by
  have k := of_decide_eq_true (List.all_eq_true.mp hx m hm)
  have f := of_decide_eq_true (List.all_eq_true.mp hx 4 (by decide))
  simp [shift] at f
  unfold shift at k
  split at k
  · rename_i q
    rcases q.1 with rfl|rfl <;> omega
  · exact k

def restOf (v l : List Nat) := l.filter fun m => !(headMods.contains m || v.contains m)
abbrev others := restOf special

theorem allowed (m : Nat) (hm : m ∈ special) : smooth m ∧ outside m := by
  have test : special.all (fun k => decide (4 ≤ k) &&
      (List.range (k+1)).all (fun d => decide (d ≤ 1 ∨ (k+1)%d ≠ 0))) = true := by decide +kernel
  have both := List.all_eq_true.mp test m hm
  simp only [Bool.and_eq_true] at both
  obtain ⟨h,g⟩ := both
  have v := of_decide_eq_true h
  have e : eligible m := by
    refine ⟨v,by omega,?_⟩
    intro d hd dv
    have le := Nat.le_of_dvd (Nat.succ_pos m) dv
    by_cases lt : d < m+1
    · have u := of_decide_eq_true (List.all_eq_true.mp g d (List.mem_range.mpr lt))
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    · omega
  refine ⟨?_,e,?_⟩ <;> simp only [special,List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨1,0,0,1,rfl⟩
    · exact ⟨2,0,1,0,rfl⟩
    · exact ⟨0,0,1,1,rfl⟩
    · exact ⟨3,0,0,1,rfl⟩
  · rcases hm with rfl|rfl|rfl|rfl <;> decide

theorem padFlex (v l : List Nat) (nv : v.Nodup) (av : ∀ m ∈ v, smooth m ∧ outside m) (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m ∧ smooth m) :
    (v ++ restOf v l).Nodup ∧ ∀ m ∈ v ++ restOf v l, smooth m ∧ outside m := by
  have other (m : Nat) (h : m ∈ restOf v l) : m ∈ l ∧ m ∉ headMods ∧ m ∉ v := by
    simpa [restOf] using h
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨nv,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    exact (other x hy).2.2 hx
  intro m hm
  rcases List.mem_append.mp hm with g|g
  · exact av m g
  obtain ⟨t,u,_⟩ := other m g
  exact ⟨(ok m t).2,(ok m t).1,u⟩

theorem pad (l : List Nat) (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m ∧ smooth m) :
    (special ++ others l).Nodup ∧ ∀ m ∈ special ++ others l, smooth m ∧ outside m :=
  padFlex special l (by decide) allowed nd ok

theorem cut (a : RS) (h : Nat) (t v : List Nat) (nd : t.Nodup) (sub : t ⊆ alive a h)
    (cv : ∀ x ∈ t, ∃ m ∈ v, x%m=a m%m) :
    t.length ≤ wt v (fun m => (used a h m).length) := by
  induction v generalizing t with
  | nil =>
    cases t with
    | nil => simp
    | cons x t => simpa using cv x (by simp)
  | cons m l ih =>
    let q := fun x => decide (x%m=a m%m)
    have p : (t.filter q).length ≤ (used a h m).length := by
      apply lenSub _ _ (nd.sublist List.filter_sublist)
      intro x hx
      obtain ⟨f,g⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨sub f,g⟩
    have r := ih (free t q) (nd.sublist List.filter_sublist)
      (fun _ e => sub (List.mem_filter.mp e).1) (by
        intro x hx
        simp [free,q] at hx
        obtain ⟨u,hu,e⟩ := cv x hx.1
        rcases List.mem_cons.mp hu with rfl|g
        · exact (hx.2 e).elim
        · exact ⟨u,g,e⟩)
    have := del t q
    rw [wt]
    omega

theorem chargeFlexFrom (w l : List Nat) (a : RS) (h : Nat)
    (initial cost : Nat) (head : initial ≤ (alive (shift a) h).length) (stable : ∀ m ∈ w, shift a m = a m)
    (pay : cost + wt w (fun m => (used (shift a) h m).length) ≤ wt w (fee (5040*h)))
    (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ 5040*h) :
    initial + cost ≤ missed a l (5040*h) +
      wt (w ++ restOf w l) (fee (5040*h)) := by
  let b := shift a
  let v := alive b h
  let q := fun x => w.any (fun m => decide (x%m=b m%m))
  let f := fun x => (restOf w l).any (fun m => decide (x%m=a m%m))
  have nd : v.Nodup := List.nodup_range.sublist List.filter_sublist
  have r := cut b h (v.filter q) w (nd.sublist List.filter_sublist)
    (fun _ e => (List.mem_filter.mp e).1) (by
      intro x hx
      obtain ⟨m,hm,g⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      exact ⟨m,hm,of_decide_eq_true g⟩)
  let t := free v q
  have nt : t.Nodup := nd.sublist List.filter_sublist
  have u : (t.filter f).length ≤ wt (restOf w l) (fee (5040*h)) := by
    apply unionFee a _ _ _ (nt.sublist List.filter_sublist)
    · intro x hx
      exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
    · exact fun m hm => pos m (List.mem_filter.mp hm).1
    · exact fun m hm => div m (List.mem_filter.mp hm).1
    · intro x hx
      obtain ⟨m,hm,g⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      exact ⟨m,hm,of_decide_eq_true g⟩
  have y : (free t f).length ≤ missed a l (5040*h) := by
    apply lenSub _ _ (nt.sublist List.filter_sublist)
    intro x hx
    obtain ⟨xt,nf⟩ := List.mem_filter.mp hx
    obtain ⟨xv,nq⟩ := List.mem_filter.mp xt
    obtain ⟨e,k⟩ := List.mem_filter.mp xv
    refine List.mem_filter.mpr ⟨e,List.all_eq_true.mpr ?_⟩
    intro m hm
    by_cases g : m ∈ headMods
    · exact decide_eq_true (protects a x k m g)
    by_cases j : m ∈ w
    · have nn : q x = false := by simpa using nq
      have e := List.any_eq_false.mp nn m j
      have same : b m = a m := stable m j
      simpa [same] using e
    have nn : f x = false := by simpa using nf
    have o : m ∈ restOf w l := by simp [restOf,g,j,hm]
    simpa using List.any_eq_false.mp nn m o
  have z := head
  have d := del v q
  have d' := del t f
  change v.length ≤ t.length + _ at d
  change _ ≤ v.length at z
  rw [wtApp]
  change cost + wt w (fun m => (used b h m).length) ≤ _ at pay
  omega

theorem chargeFlex (w l : List Nat) (a : RS) (h : Nat)
    (cost : Nat) (stable : ∀ m ∈ w, shift a m = a m)
    (pay : cost + wt w (fun m => (used (shift a) h m).length) ≤ wt w (fee (5040*h)))
    (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ 5040*h) :
    award (price a)*h + cost ≤ missed a l (5040*h) +
      wt (w ++ restOf w l) (fee (5040*h)) := by
  apply chargeFlexFrom w l a h _ cost _ stable pay pos div
  have z := periodCount (shift a) h
  rwa [(keeps a).1] at z

theorem chargeAll (l : List Nat) (a : RS) (h : Nat)
    (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ 5040*h) :
    (award (price a)+credit a)*h ≤ missed a l (5040*h) +
      wt (special ++ others l) (fee (5040*h)) := by
  rw [Nat.add_mul]
  apply chargeFlex special l a h _ _ _ pos div
  · intro m j
    simp only [special,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl|rfl <;> simp [shift]
  · rw [← (keeps a).2]
    exact four (shift a) h (by simp [shift]; split <;> omega)
      (by simp [shift]; split <;> omega)

/-- Per-profile lower bound. The units on the right side are parts in ten million. -/
theorem density (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    (award (price a)+credit a)*(b*10000000) ≤
      missed a l (size b) + 2915255*(5040*b) := by
  have h := chargeAll l a (b*10000000)
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  obtain ⟨n,v⟩ := pad l nd ok
  have t := tailBound _ (5040*b) n v
  rw [Nat.mul_assoc 5040 b 10000000] at t
  unfold size
  omega

/-- The 7-smooth classes always miss at least 0.0334745 of the integers. -/
theorem universal (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    334745 * size b ≤ 10000000 * missed a l (size b) := by
  have t := density l a nd ok b div
  have z := Nat.mul_le_mul_right (b*10000000) (guarantee a)
  unfold size at *
  omega

theorem outer (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b)
    (profile : Profiles.profile a ∈ Profiles.outer) :
    12 * size b ≤ 125 * missed a l (size b) := by
  have t := density l a nd ok b div
  have e : 1962 ≤ award (price a)+credit a := Nat.le_trans (outerScore a profile) (Nat.le_add_right _ _)
  have z := Nat.mul_le_mul_right (b*10000000) e
  unfold size at *
  omega

theorem top (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b)
    (profile : Profiles.profile a = 111111) :
    18466 * size b ≤ 100000 * missed a l (size b) := by
  have t := density l a nd ok b div
  have e : 2400 ≤ award (price a)+credit a := Nat.le_trans (topScore a profile) (Nat.le_add_right _ _)
  have z := Nat.mul_le_mul_right (b*10000000) e
  unfold size at *
  omega

theorem necessaryZ (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (hb : 0<b) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : coversZ a (l ++ extra)) : size b < 30 * wt extra (fee (size b)) := by
  let r : RS := fun m => (a m % (m : Int)).toNat
  have h := universal l r nd ok b (fun m hm => div m (List.mem_append_left _ hm))
  have z : size b < 30 * missed r l (size b) := by unfold size at *; omega
  refine Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left _ ?_)
  apply unionFee r _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := restrictNat a _ cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩

end EP273.RowProof

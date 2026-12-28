import OuterRectangleProduct273
import OuterLaminarLop273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem lop_prod_perm (f : Nat→Nat) (xs ys : List Nat) (h : xs.Perm ys) : prod f xs=prod f ys := by
  induction h with
  | nil=>rfl
  | cons x h ih=>change f x*_ =f x*_; rw [ih]
  | swap x y xs=>simp [prod,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

/-- Dropping factors in [0,1] can only increase a product, with arbitrary
integer denominators. Selected factors may be listed in a different order. -/
theorem conflict_ratio_subset (a b : Nat→Nat) (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ e∈xs,e∈ys) (hle : ∀ e∈ys,a e≤b e) :
    prod a ys*prod b xs≤prod a xs*prod b ys := by
  induction xs generalizing ys with
  | nil=>
    simp [prod]
    exact prod_mono _ _ _ hle
  | cons e xs ih=>
    have he:=hsub e (by simp)
    have hn:=List.nodup_cons.mp hnd
    have hs : ∀ f∈xs,f∈ys.erase e := by
      intro f hf
      have hne:f≠e := by intro h; subst f; exact hn.1 hf
      exact (List.mem_erase_of_ne hne).mpr (hsub f (by simp [hf]))
    have hh:=ih (ys.erase e) hn.2 hs (fun f hf=>hle f (List.mem_of_mem_erase hf))
    rw [lop_prod_perm a ys (e::ys.erase e) (List.perm_cons_erase he),lop_prod_perm b ys (e::ys.erase e) (List.perm_cons_erase he)]
    change (a e*prod a (ys.erase e))*(b e*prod b xs)≤(a e*prod a xs)*(b e*prod b (ys.erase e))
    calc
      _=(prod a (ys.erase e)*prod b xs)*(a e*b e) := by ac_rfl
      _≤(prod a xs*prod b (ys.erase e))*(a e*b e) := Nat.mul_le_mul_right _ hh
      _=_ := by ac_rfl

/-- Weaken a per-atom bound from all conflicts to any distinct subset. -/
theorem conflict_atom_subset (a b : Nat→Nat) (full chosen : List Nat) (mu C f d : Nat)
    (hnd : chosen.Nodup) (hsub : ∀ e∈chosen,e∈full) (hle : ∀ e∈full,a e≤b e)
    (hb : ∀ e∈full,0<b e)
    (hcap : mu*d*prod b full≤C*f*prod a full) :
    mu*d*prod b chosen≤C*f*prod a chosen := by
  have hh:=conflict_ratio_subset a b chosen full hnd hsub hle
  apply Nat.le_of_mul_le_mul_right _ (prod_pos _ _ hb)
  calc
    _=(mu*d*prod b full)*prod b chosen := by ac_rfl
    _≤(C*f*prod a full)*prod b chosen := Nat.mul_le_mul_right _ hcap
    _=(C*f)*(prod a full*prod b chosen) := by ac_rfl
    _≤(C*f)*(prod a chosen*prod b full) := Nat.mul_le_mul_left _ hh
    _=_ := by ac_rfl

theorem lop_prod_all_one (f : Nat→Nat) (S : List Nat) (h : ∀ p∈S,f p=1) : prod f S=1 := by
  induction S with
  | nil=>rfl
  | cons p ps ih=>change f p*prod f ps=1; rw [h p (by simp),ih (fun r hr=>h r (by simp [hr])),Nat.one_mul]

theorem conflict_owner_one (S : List Nat) (p k : Nat) (hnd : S.Nodup) (hp : p∈S) :
    prod (fun q=>if p=q then k else 1) S=k := by
  induction S with
  | nil=>simp at hp
  | cons q qs ih=>
    have hn:=List.nodup_cons.mp hnd
    change (if p=q then k else 1)*prod (fun q=>if p=q then k else 1) qs=k
    rcases List.mem_cons.mp hp with h|h
    · subst q
      have he : prod (fun q=>if p=q then k else 1) qs=1 := by
        apply lop_prod_all_one
        intro r hr
        have hne:p≠r := by intro h; subst r; exact hn.1 hr
        simp [hne]
      rw [if_pos rfl,he,Nat.mul_one]
    · have hne:p≠q := by intro he; subst q; exact hn.1 h
      rw [if_neg hne,Nat.one_mul]
      exact ih hn.2 h

/-- An arbitrary owner assignment partitions a global conflict product
exactly into the per-coordinate conflict lists. -/
theorem conflict_owner_product (S N : List Nat) (owner f : Nat→Nat)
    (hnd : S.Nodup) (howner : ∀ e∈N,owner e∈S) :
    prod (fun p=>prod f (N.filter (fun e=>owner e==p))) S=prod f N := by
  induction N with
  | nil=>
    apply lop_prod_all_one
    intro p _
    rfl
  | cons e N ih=>
    have he : (fun p=>prod f ((e::N).filter (fun x=>owner x==p)))=
      (fun p=>(if owner e=p then f e else 1)*prod f (N.filter (fun x=>owner x==p))) := by
      funext p
      by_cases h:owner e=p <;> simp [List.filter_cons,h,prod]
    rw [he,prod_mul,conflict_owner_one S (owner e) (f e) hnd (howner e (by simp)),ih (fun r hr=>howner r (by simp [hr]))]
    rfl

#print axioms conflict_atom_subset
#print axioms conflict_owner_product
end EP273.CliqueLLL

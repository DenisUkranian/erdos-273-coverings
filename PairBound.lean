import Restricted
/-! Combining the two slices with the smooth density lower bound. -/
namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 4000000

def touches (q r m : Nat) := decide (q ∣ m ∨ r ∣ m)

theorem pairBound (a : RS) (l : List Nat) (q r : Nat) (p : prime q) (pr : prime r)
    (g : 7<q) (lt : q<r) (c : Plan) (valid : good q r c)
    (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m) (sp : ∀ m ∈ l, supported q r m)
    (cv : covers a l) : 31 ≤ (l.filter (touches q r)).length := by
  apply Nat.le_of_not_gt
  intro few
  let s := l.filter fun m => !(touches q r m)
  let t := l.filter (touches q r)
  let u := t.filter fun m => decide (m ∈ c.left)
  let rest := t.filter fun m => !(decide (m ∈ c.left))
  let v := rest.filter fun m => decide (m ∈ c.right)
  let w := rest.filter fun m => !(decide (m ∈ c.right))
  have card : w.length+u.length+v.length ≤ 30 := by
    have e : u.length + rest.length = t.length := cutSum t fun m => decide (m ∈ c.left)
    have f : v.length + w.length = rest.length := cutSum rest fun m => decide (m ∈ c.right)
    change t.length < 31 at few
    omega
  have ns : s.Sublist l := List.filter_sublist
  have nt : t.Sublist l := List.filter_sublist
  have nr : rest.Sublist l := List.filter_sublist.trans nt
  have nw : w.Sublist l := List.filter_sublist.trans nr
  have lu : u.length ≤ c.left.length := lenSub _ _
    ((nd.sublist nt).sublist List.filter_sublist)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have lv : v.length ≤ c.right.length := lenSub _ _
    ((nd.sublist nr).sublist List.filter_sublist)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have bound := boundCost a q r c u v w (nd.sublist nw) valid lu lv card (by
    intro m hm
    obtain ⟨hr,hv⟩ := List.mem_filter.mp hm
    obtain ⟨ht,hu⟩ := List.mem_filter.mp hr
    obtain ⟨hl,h⟩ := List.mem_filter.mp ht
    exact ⟨ok m hl,sp m hl,of_decide_eq_true h,by simpa using hu,by simpa using hv⟩)
  obtain ⟨b,pb,dv⟩ := shared (q::r::l) (by
    intro m h
    rcases List.mem_cons.mp h with e|h
    · omega
    rcases List.mem_cons.mp h with e|h
    · omega
    have := (ok m h).1
    omega)
  let L := size (945*b)
  have lp : 0<L := by unfold L size; omega
  have mul : b ∣ L := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left b 945)
    (Nat.dvd_mul_right _ 10000000)) (Nat.dvd_mul_left _ 5040)
  have div (m : Nat) (h : m ∈ q::r::l) := Nat.dvd_trans (dv m h) mul
  have dl (m : Nat) (hm : m ∈ l) := div m (by simp [hm])
  have ds (m : Nat) (hm : m ∈ s) := dl m (ns.subset hm)
  have avoid (m : Nat) (hm : m ∈ s) : ¬q ∣ m ∧ ¬r ∣ m := by
    simpa [touches] using (List.mem_filter.mp hm).2
  have core (m : Nat) (hm : m ∈ s) : eligible m ∧ smooth m := by
    have ml := ns.subset hm
    refine ⟨ok m ml,?_⟩
    rcases split q m (ok m ml) (fun z pz gz d =>
      (sp m ml z pz gz d).resolve_right (by intro e; subst z; exact (avoid m hm).2 d)) with z|z
    · exact z
    obtain ⟨i,n,_,e⟩ := z
    exact ((avoid m hm).1 ⟨_,e⟩).elim
  have h0 := RowProof.density20 s a (nd.sublist ns) core b ds
  have lo : 50170*L ≤ missed a s L*1000000 := by
    change 88506643*L ≤ 1764000000*missed a s L at h0
    omega
  let ts := [retain a q u,retain a r v]
  have soundT : sound L ts := by
    refine ⟨by simp [ts,retain,Nat.ne_of_lt lt],?_⟩
    intro z hz
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨p,div _ (by simp [retain])⟩
    · exact ⟨pr,div _ (by simp [retain])⟩
  have clean (z : Rule) (hz : z ∈ ts) (m : Nat) (hm : m ∈ s) : ¬z.q ∣ m := by
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (avoid m hm).1
    · exact (avoid m hm).2
  have main := boxPrice a s w ts 1000000 L lp ds soundT clean
    (fun _ h => dl _ (nw.subset h)) (by
      intro x hx
      obtain ⟨hs,goodx⟩ := List.mem_filter.mp hx
      obtain ⟨m,hm,eq⟩ := cv x
      have hit : touches q r m = true := by
        apply Classical.byContradiction
        intro h
        have z : m ∈ s := List.mem_filter.mpr ⟨hm,by simp [h]⟩
        exact (of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hs).2 m z)) eq
      have mt : m ∈ t := List.mem_filter.mpr ⟨hm,hit⟩
      have mr : m ∈ rest := by
        by_cases h : m ∈ c.left
        · exact (ruledOut a q u x m (valid.2.1 m h).1
            (List.mem_filter.mpr ⟨mt,decide_eq_true h⟩) eq
            (List.all_eq_true.mp goodx (retain a q u) (by simp [ts]))).elim
        exact List.mem_filter.mpr ⟨mt,by simp [h]⟩
      by_cases h : m ∈ c.right
      · exact (ruledOut a r v x m (valid.2.2.1 m h)
          (List.mem_filter.mpr ⟨mr,decide_eq_true h⟩) eq
          (List.all_eq_true.mp goodx (retain a r v) (by simp [ts]))).elim
      exact ⟨m,List.mem_filter.mpr ⟨mr,by simp [h]⟩,eq⟩)
  have up := Nat.mul_lt_mul_of_pos_right bound lp
  rw [Nat.mul_assoc] at main
  have btm := Nat.mul_le_mul_left (widthAll ts) lo
  rw [←Nat.mul_assoc,Nat.mul_comm _ 50170] at btm
  exact (Nat.not_lt_of_le (Nat.le_trans btm main)) up

end EP273.Rotation

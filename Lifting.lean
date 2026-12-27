import Weighted
/-! Exact fibre counts on a period enlarged by an arbitrary multiplier. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem factorPeriod {L m : Nat} (lp : 0<L) :
    period L m * L.gcd m = m := by
  apply Nat.eq_of_mul_eq_mul_left lp
  rw [← Nat.mul_assoc,mulPeriod,Nat.mul_comm _ (L.gcd m),Nat.gcd_mul_lcm]

/-- A period-sized orbit hits every compatible phase. -/
theorem liftPhase (x L m a : Nat) (lp : 0<L) (mp : 0<m)
    (agree : x%(L.gcd m)=a%(L.gcd m)) :
    ∃ i < period L m, (x+L*i)%m=a%m := by
  let g := L.gcd m
  let p := period L m
  have eq : p*g=m := factorPeriod lp
  have gp : 0<g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right L m) mp
  have pp : 0<p := Nat.pos_of_dvd_of_pos (show p ∣ m from ⟨g,eq.symm⟩) mp
  let f := fun i => (x+L*i)%m/g
  have low (b : Nat) : b%m/g < p := by
    rw [Nat.div_lt_iff_lt_mul gp,eq]
    exact Nat.mod_lt _ mp
  have rem (i : Nat) : ((x+L*i)%m)%g=x%g := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right L m),stay (Nat.gcd_dvd_left L m)]
  have inj (i : Nat) (hi : i ∈ List.range p) (j : Nat) (hj : j ∈ List.range p)
      (h : f i = f j) : i=j := by
    have t := Nat.mod_add_div ((x+L*i)%m) g
    have u := Nat.mod_add_div ((x+L*j)%m) g
    unfold f at h
    rw [rem,h] at t
    rw [rem] at u
    have e := t.symm.trans u
    have d : i/p=j/p := by
      rw [Nat.div_eq_of_lt (List.mem_range.mp hi),Nat.div_eq_of_lt (List.mem_range.mp hj)]
    exact Nat.le_antisymm (sameBlock pp d (periodDiff lp e))
      (sameBlock pp d.symm (periodDiff lp e.symm))
  have hit : a%m/g ∈ (List.range p).map f := by
    apply Classical.byContradiction
    intro no
    have le := lenSub (a%m/g :: (List.range p).map f) (List.range p)
      (List.nodup_cons.mpr ⟨no,ndMap f List.nodup_range inj⟩) (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|t
        · exact List.mem_range.mpr (low a)
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
        exact List.mem_range.mpr (low _))
    simp at le
    omega
  obtain ⟨i,hi,h⟩ := List.mem_map.mp hit
  have t := Nat.mod_add_div ((x+L*i)%m) g
  have u := Nat.mod_add_div (a%m) g
  unfold f at h
  rw [rem,h,show x%g=a%g from agree] at t
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right L m)] at u
  exact ⟨i,List.mem_range.mp hi,t.symm.trans u⟩

theorem liftCount (x L m a q : Nat) (lp : 0<L) (qp : 0<q) (dv : m ∣ L*q)
    (agree : x%(L.gcd m)=a%(L.gcd m)) :
    ((List.range q).filter (fun i => decide ((x+L*i)%m=a%m))).length = q / period L m := by
  have ub := projected (fun _ => a) x L m q lp qp dv (List.range q) List.nodup_range (by simp)
  apply Nat.le_antisymm ub
  have mp := Nat.pos_of_dvd_of_pos dv (Nat.mul_pos lp qp)
  obtain ⟨i,hi,w⟩ := liftPhase x L m a lp mp agree
  let p := period L m
  have pp : 0<p := by unfold p;omega
  let f := fun j => i+p*j
  have lb := lenSub ((List.range (q/p)).map f)
    ((List.range q).filter (fun j => decide ((x+L*j)%m=a%m)))
    (ndMap f List.nodup_range (fun _ _ _ _ h =>
      Nat.eq_of_mul_eq_mul_left pp (Nat.add_left_cancel h))) (by
      intro b hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      apply List.mem_filter.mpr
      constructor
      · apply List.mem_range.mpr
        have h := Nat.mul_le_mul_left p (List.mem_range.mp hj)
        rw [Nat.mul_succ,Nat.mul_div_cancel' (periodDiv lp dv)] at h
        unfold f p at *
        omega
      apply decide_eq_true
      unfold f p
      rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,mulPeriod,stay (Nat.dvd_lcm_right L m)]
      exact w)
  simpa [p] using lb

theorem combineResidues {m n x y : Nat} (u : x%m=y%m) (v : x%n=y%n) :
    x%(m.lcm n)=y%(m.lcm n) :=
  sameMod (Nat.lcm_dvd (diff u) (diff v)) (Nat.lcm_dvd (diff u.symm) (diff v.symm))

/-- When both gcd tests hold, every point of the projected intersection
lifts to exactly the expected number of simultaneous hits. -/
theorem pairLift (x L m n a b q : Nat) (lp : 0<L) (qp : 0<q)
    (dm : m ∣ L*q) (dn : n ∣ L*q)
    (edge : m.gcd n=(L.gcd m).gcd (L.gcd n))
    (joint : L.gcd (m.lcm n)=(L.gcd m).lcm (L.gcd n))
    (left : x%(L.gcd m)=a%(L.gcd m)) (right : x%(L.gcd n)=b%(L.gcd n)) :
    ((List.range q).filter (fun i => decide
      ((x+L*i)%m=a%m ∧ (x+L*i)%n=b%n))).length = q / period L (m.lcm n) := by
  have compatible : a%(m.gcd n)=b%(m.gcd n) := by
    rw [edge]
    exact (descend (Nat.gcd_dvd_left _ _) left.symm).trans
      (descend (Nat.gcd_dvd_right _ _) right)
  obtain ⟨j,_,h⟩ := liftPhase a m n b (Nat.pos_of_dvd_of_pos dm (Nat.mul_pos lp qp))
    (Nat.pos_of_dvd_of_pos dn (Nat.mul_pos lp qp)) compatible
  let r := a+m*j
  have hm : r%m=a%m := Nat.add_mul_mod_self_left _ _ _
  have hn : r%n=b%n := h
  have h0 : x%(L.gcd (m.lcm n))=r%(L.gcd (m.lcm n)) := by
    rw [joint]
    exact combineResidues (left.trans (descend (Nat.gcd_dvd_right L m) hm.symm))
      (right.trans (descend (Nat.gcd_dvd_right L n) hn.symm))
  have eq : (fun i => decide ((x+L*i)%m=a%m ∧ (x+L*i)%n=b%n)) =
      (fun i => decide ((x+L*i)%(m.lcm n)=r%(m.lcm n))) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun g => combineResidues (g.1.trans hm.symm) (g.2.trans hn.symm),
      fun g => ⟨(descend (Nat.dvd_lcm_left _ _) g).trans hm,
                 (descend (Nat.dvd_lcm_right _ _) g).trans hn⟩⟩
  rw [eq]
  exact liftCount _ _ _ _ _ lp qp (Nat.lcm_dvd dm dn) h0

end EP273.Distortion

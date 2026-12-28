import MaskFinalReductionGeneric273
import MaskCompleteRegistry273
namespace EP273.Reduction
set_option autoImplicit false

def liftHalf (b : Nat) (a : Nat×Nat) : Class :=
  ⟨2*a.1,2*a.2+b⟩

def oldTail (ys : List Class) (b : Nat) : List Class :=
  ys.filter (fun a => decide (a.modulus ∉ coreMods ∧ a.residue%2=b))

theorem lift_moduli (ys : List Class) (hl : Legal ys) (b : Nat) (t : List (Nat×Nat))
    (ht : t.map Prod.fst=(remainingHalf ys b).map Prod.fst) :
    (t.map (liftHalf b)).map Class.modulus=(oldTail ys b).map Class.modulus := by
  have h : (fun a : Nat×Nat => (liftHalf b a).modulus)=(fun a=>2*a.1) := rfl
  rw [List.map_map,Function.comp_def,h]
  have hmap : t.map (fun a : Nat×Nat => 2*a.1) = (t.map Prod.fst).map (fun n=>2*n) := by simp [List.map_map,Function.comp_def]
  rw [hmap,ht]
  unfold remainingHalf oldTail
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a ha
  have hm := (List.mem_filter.mp ha).1
  obtain ⟨n,hn,hmod⟩ := allowed_even a.modulus (hl.2 a hm)
  omega

theorem oldTail_mem (ys : List Class) (b : Nat) (a : Class) (ha : a∈oldTail ys b) :
    a∈ys ∧ a.modulus∉coreMods ∧ a.residue%2=b := by
  obtain ⟨h1,h2⟩ := List.mem_filter.mp ha
  exact ⟨h1,of_decide_eq_true h2⟩

theorem lifted_tail_legal (ys : List Class) (hl : Legal ys) (t0 t1 : List (Nat×Nat))
    (ht0 : t0.map Prod.fst=(remainingHalf ys 0).map Prod.fst)
    (ht1 : t1.map Prod.fst=(remainingHalf ys 1).map Prod.fst) :
    Legal (t0.map (liftHalf 0)++t1.map (liftHalf 1)) := by
  have h0 := lift_moduli ys hl 0 t0 ht0
  have h1 := lift_moduli ys hl 1 t1 ht1
  constructor
  · unfold UniqueModuli
    rw [List.map_append,h0,h1]
    apply List.pairwise_append.mpr
    refine ⟨List.Nodup.sublist (List.filter_sublist.map _) hl.1,
      List.Nodup.sublist (List.filter_sublist.map _) hl.1,?_⟩
    intro m hm n hn heq
    obtain ⟨a,ha,hea⟩ := List.mem_map.mp hm
    obtain ⟨b,hb,heb⟩ := List.mem_map.mp hn
    have ha' := oldTail_mem ys 0 a ha
    have hb' := oldTail_mem ys 1 b hb
    have he := modulus_inj_of_unique ys hl.1 a b ha'.1 hb'.1 (by omega)
    rw [he] at ha'
    omega
  · intro a ha
    have hm : a.modulus∈((t0.map (liftHalf 0)++t1.map (liftHalf 1)).map Class.modulus) :=
      List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [List.map_append,h0,h1] at hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
      rw [←he]; exact hl.2 c (oldTail_mem ys 0 c hc).1
    · obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
      rw [←he]; exact hl.2 c (oldTail_mem ys 1 c hc).1

theorem lifted_half_hit (b x : Nat) (a : Nat×Nat) (hb : b<2) (ha : 0<a.1)
    (hh : HalfHits a x) : Hits (liftHalf b a) (2*x+b) := by
  unfold Hits liftHalf
  have hres : (2*a.2+b)%2=b := by omega
  have hq : (2*a.2+b)/2=a.2 := by omega
  exact (parity_hit_iff a.1 (2*a.2+b) x b ha hb).mpr ⟨hres.symm,by simpa [HalfHits,hq] using hh⟩

/-- Every legal original cover yields a literal indexed raw mask and a legal
distinct-modulus original-coordinate family covering its live residues. -/
theorem normalize_to_lifted_mask_row_generic (registry : List PatternEntry)
    (hreg : registry.map (fun e=>(e.left.mods,e.right.mods))=allParityPatterns)
    (xs : List Class) (hl : Legal xs) (hc : NatCover xs) :
    ∃ ys : List Class, Legal ys ∧ ∃ P : Nat, 0<P ∧ 360∣P ∧
      ∃ i<rowCount, ∃ t : List Class, Legal t ∧
      t.map Class.modulus=(oldTail ys 0).map Class.modulus++(oldTail ys 1).map Class.modulus ∧
      (∀ a∈t,a.modulus∣2*P) ∧
      ∀ x<2*P,(rowWord i).testBit (x%720)=true → ∃ a∈t,Hits a x := by
  obtain ⟨ys,hyl,P,hP,h360,i,hi,t0,t1,ht0,ht1,hd0,hd1,hcov0,hcov1⟩ :=
    normalize_to_mask_row_generic registry hreg xs hl hc
  let t := t0.map (liftHalf 0)++t1.map (liftHalf 1)
  have hlegal : Legal t := lifted_tail_legal ys hyl t0 t1 ht0 ht1
  refine ⟨ys,hyl,P,hP,h360,i,hi,t,hlegal,?_,?_,?_⟩
  · simp [t,List.map_append,lift_moduli ys hyl 0 t0 ht0,lift_moduli ys hyl 1 t1 ht1]
  · intro a ha
    unfold t at ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact Nat.mul_dvd_mul_left 2 (hd0 b hb)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact Nat.mul_dvd_mul_left 2 (hd1 b hb)
  · intro x hx hbit
    let b := x%2
    let y := x/2
    have hb : b<2 := Nat.mod_lt x (by decide)
    have hy : y<P := by dsimp [y]; omega
    have he : x=2*y+b := by dsimp [y,b]; omega
    have hidx : x%720=2*(y%360)+b := by
      calc
        x%720 = (2*y+b)%720 := congrArg (fun n => n%720) he
        _ = 2*(y%360)+b := mod_double 360 y b (by decide) hb
    rw [hidx] at hbit
    have hcases : b=0 ∨ b=1 := by omega
    rcases hcases with h|h
    · have hbit0 : (rowWord i).testBit (2*(y%360))=true := by simpa [h] using hbit
      obtain ⟨a,ha,hh⟩ := hcov0 y hy hbit0
      have hm : liftHalf 0 a∈t := List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      have hpos : 0<a.1 := Nat.pos_of_dvd_of_pos (hd0 a ha) hP
      refine ⟨liftHalf 0 a,hm,?_⟩
      rw [he,h]
      exact lifted_half_hit 0 y a (by decide) hpos hh
    · have hbit1 : (rowWord i).testBit (2*(y%360)+1)=true := by simpa [h] using hbit
      obtain ⟨a,ha,hh⟩ := hcov1 y hy hbit1
      have hm : liftHalf 1 a∈t := List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      have hpos : 0<a.1 := Nat.pos_of_dvd_of_pos (hd1 a ha) hP
      refine ⟨liftHalf 1 a,hm,?_⟩
      rw [he,h]
      exact lifted_half_hit 1 y a (by decide) hpos hh

#print axioms normalize_to_lifted_mask_row_generic
end EP273.Reduction
namespace EP273.Reduction
theorem normalize_to_lifted_mask_row (xs : List Class) (hl : Legal xs) (hc : NatCover xs) :
    ∃ ys : List Class, Legal ys ∧ ∃ P : Nat, 0<P ∧ 360∣P ∧
      ∃ i<rowCount, ∃ t : List Class, Legal t ∧
      t.map Class.modulus=(oldTail ys 0).map Class.modulus++(oldTail ys 1).map Class.modulus ∧
      (∀ a∈t,a.modulus∣2*P) ∧
      ∀ x<2*P,(rowWord i).testBit (x%720)=true → ∃ a∈t,Hits a x :=
  normalize_to_lifted_mask_row_generic patternRegistry patternRegistry_exact xs hl hc

#print axioms normalize_to_lifted_mask_row
end EP273.Reduction

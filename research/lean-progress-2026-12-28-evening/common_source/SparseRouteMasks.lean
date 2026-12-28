import PackedLawRow
import PrefixAssembly

/-! Efficient exact interval masks for E source slot zero. Rather
than kernel-reducing 5760 separate recursive mask entries per slot,
enumerate only the ordinary residue interval (at most 485 integers
for one positive-power target slot). Unique CRT lanes guarantee no
carry. -/
namespace EP273.SparseRouteMasks
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixAssembly
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.SlotRouting
set_option autoImplicit false

theorem unitAt_unit (i : Nat) : Nat.gcd (unitAt i) W=1 := by
  have h : Nat.gcd W (EP273.PrefixGate.prod
    [5006^(axisDigit i 1 2),6007^(axisDigit i 2 4),6436^(axisDigit i 8 6),
     1366^(axisDigit i 48 10),6931^(axisDigit i 480 12)])=1 := by
    apply EP273.PrefixGate.gcd_product
    intro x hx
    simp at hx
    rcases hx with e|e|e|e|e <;> subst x <;>
      exact Nat.gcd_pow_right_of_gcd_eq_one (by decide)
  simp only [EP273.PrefixGate.prod,Nat.mul_one] at h
  unfold unitAt
  -- Associate the product and use Euclidean gcd invariance under modulus.
  have H : Nat.gcd W (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*
   6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*
   6931^(axisDigit i 480 12))=1 := by
    simpa [Nat.mul_assoc] using h
  rw [←Nat.gcd_rec W _]
  exact H

def oneLane (b i v : Nat) : Nat := 2^(b*i)*v

theorem oneLane_digit (b i j v : Nat) (hb : 0<b) (hv : v<2^b) :
    digit (oneLane b i v) b j=if j=i then v else 0 := by
  by_cases he : j=i
  · subst j
    unfold digit oneLane
    rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.mod_eq_of_lt hv,if_pos rfl]
  · rw [if_neg he]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [digit_bit,Nat.zero_testBit]
    by_cases ht : t<b
    · unfold oneLane
      rw [Nat.testBit_two_pow_mul]
      by_cases hji : j<i
      · have hm := Nat.mul_le_mul_left b (show j+1≤i from by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        have hlt : b*j+t<b*i := by omega
        simp [ht,hlt,Nat.not_le_of_lt hlt]
      · have hm := Nat.mul_le_mul_left b (show i+1≤j from by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        have hle : b≤b*j+t-b*i := by omega
        have hpow := Nat.pow_le_pow_right (show 1≤2 by decide) hle
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)
        simp [ht,hz]
    · simp [ht]

theorem oneLane_width (b i n v : Nat) (hi : i<n) (hv : v<2^b) :
    oneLane b i v<2^(b*n) := by
  unfold oneLane
  have hh := Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos (b*i))
  rw [←Nat.pow_add] at hh
  have hle := Nat.mul_le_mul_left b (show i+1≤n from by omega)
  rw [Nat.mul_add,Nat.mul_one] at hle
  exact Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) hle)

def selectedResidues (lo hi : Nat) : List Nat :=
  (List.range' lo (hi+1-lo)).filter (fun r=>decide (r<W ∧ Nat.gcd r W=1))

theorem selected_mem (lo hi r : Nat) :
    r∈selectedResidues lo hi ↔ lo≤r ∧ r≤hi ∧ r<W ∧ Nat.gcd r W=1 := by
  unfold selectedResidues
  rw [List.mem_filter,List.mem_range'_1]
  constructor
  · intro h
    have hh : r<W ∧ Nat.gcd r W=1 := of_decide_eq_true h.2
    exact ⟨h.1.1,by have := h.1.2; have := h.1.1; omega,hh.1,hh.2⟩
  · intro h
    exact ⟨⟨h.1,by have := h.2.1; omega⟩,decide_eq_true ⟨h.2.2.1,h.2.2.2⟩⟩

theorem selected_nodup (lo hi : Nat) : (selectedResidues lo hi).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range'

def intervalMask (b lo hi : Nat) : Nat :=
  wt (selectedResidues lo hi) (fun r=>oneLane b (indexOf r) (2^b-1))

theorem interval_mask_digit (b lo hi i : Nat) (hb : 0<b) (hi' : i<lanes) :
    digit (intervalMask b lo hi) b i=
      if lo≤unitAt i ∧ unitAt i≤hi then 2^b-1 else 0 := by
  let rs:=selectedResidues lo hi
  let term:=fun r=>oneLane b (indexOf r) (2^b-1)
  have hpos:=Nat.two_pow_pos b
  have hval : 2^b-1<2^b := by omega
  have hmem (r : Nat) (hr : r∈rs) : r<W ∧ Nat.gcd r W=1 :=
    ⟨((selected_mem lo hi r).1 hr).2.2.1,((selected_mem lo hi r).1 hr).2.2.2⟩
  have ht (j : Nat) (hj : j<lanes) :
      wt rs (fun r=>digit (term r) b j)=
        wt rs (fun r=>if r=unitAt j then 2^b-1 else 0) := by
    apply wt_congr
    intro r hr
    unfold term
    rw [oneLane_digit b (indexOf r) j (2^b-1) hb hval]
    have he : j=indexOf r ↔ r=unitAt j := by
      constructor
      · intro h
        rw [h]
        exact ((unitAt_index r (hmem r hr).1 (hmem r hr).2).2).symm
      · intro h
        rw [h,index_unitAt j hj]
    by_cases h : j=indexOf r
    · rw [if_pos h,if_pos (he.mp h)]
    · rw [if_neg h,if_neg (fun hh=>h (he.mpr hh))]
  have hs (j : Nat) (hj : j<lanes) :
      wt rs (fun r=>digit (term r) b j)=
        if unitAt j∈rs then 2^b-1 else 0 := by
    rw [ht j hj]
    by_cases hm : unitAt j∈rs
    · rw [if_pos hm]
      exact wt_one_key rs _ _ (selected_nodup lo hi) hm
    · rw [if_neg hm]
      calc
        _ = wt rs (fun _=>0) := by
          apply wt_congr
          intro r hr
          have hh : r≠unitAt j := by intro h; exact hm (h ▸ hr)
          simp [hh]
        _ = 0 := wt_zero rs
  have hsum (zs : List Nat) :
      wt zs term=wt (zs.map term) id := by
    induction zs with
    | nil=>rfl
    | cons r zs ih=>simp [wt,ih,id]
  unfold intervalMask
  change digit (wt rs term) b i=_
  rw [hsum]
  change digit (wt (rs.map term) (fun P=>P)) b i=_
  rw [digit_sum_exact (rs.map term) b lanes i hb (by
    intro P hP
    obtain ⟨r,hr,he⟩:=List.mem_map.mp hP
    rw [←he]
    exact oneLane_width _ _ _ _ (idx_lt r) hval)
    (by
      intro j hj
      have hmap (xs : List Nat) : wt (xs.map term) (fun P=>digit P b j)=wt xs (fun r=>digit (term r) b j) := by
        induction xs with
        | nil=>rfl
        | cons r xs ih=>simp [wt,ih]
      rw [hmap,hs j hj]
      split <;> omega)
    hi']
  have hmap (xs : List Nat) : wt (xs.map term) (fun P=>digit P b i)=wt xs (fun r=>digit (term r) b i) := by
    induction xs with
    | nil=>rfl
    | cons r xs ih=>simp [wt,ih]
  rw [hmap,hs i hi']
  have he : unitAt i∈rs ↔ lo≤unitAt i ∧ unitAt i≤hi := by
    rw [show rs=selectedResidues lo hi from rfl,selected_mem]
    simp [unitAt_unit i,show unitAt i<W from Nat.mod_lt _ (by decide)]
  by_cases h : unitAt i∈rs
  · rw [if_pos h,if_pos (he.mp h)]
  · rw [if_neg h,if_neg (fun z=>h (he.mpr z))]

/-- Lower endpoint for the sparse source interval. -/
theorem ceil_le_iff (a x r : Nat) (hx : 0<x) :
    ceilDiv a x≤r ↔ a≤r*x := by
  constructor
  · intro h
    have hh:=ceil_ge a x hx
    have hm:=Nat.mul_le_mul_left x h
    rw [Nat.mul_comm r x]
    exact Nat.le_trans hh hm
  · intro h
    rw [ceil_formula a x hx]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hx).2
    rw [Nat.add_one_mul]
    have hp : a+x-1<r*x+x := by omega
    exact hp

def sparseSurviveMask (b q j t : Nat) : Nat :=
  intervalMask b (ceilDiv (t*W) (q^j))
    (min (240000/(q^j)) (((t+1)*W-1)/(q^j)))

/-- The sparse mask is semantically identical to the retained slot
predicate used by common.cpp, even for an empty ordinary interval. -/
theorem sparse_survive_digit (b q j t i : Nat) (hb : 0<b)
    (hq : 0<q) (hi : i<lanes) :
    digit (sparseSurviveMask b q j t) b i=
      if unitAt i*q^j≤240000 ∧ slot (unitAt i*q^j)=t then 2^b-1 else 0 := by
  have hx : 0<q^j := Nat.pow_pos hq
  unfold sparseSurviveMask
  rw [interval_mask_digit _ _ _ _ hb hi]
  have he :
      ceilDiv (t*W) (q^j)≤unitAt i ∧
          unitAt i≤ min (240000/q^j) (((t+1)*W-1)/q^j) ↔
      unitAt i*q^j≤240000 ∧ slot (unitAt i*q^j)=t := by
    rw [ceil_le_iff _ _ _ hx,Nat.le_min,
      Nat.le_div_iff_mul_le hx,Nat.le_div_iff_mul_le hx]
    unfold slot
    have hW : 0<W := by decide
    have hpos : 0<(t+1)*W := Nat.mul_pos (by omega) hW
    constructor
    · rintro ⟨h1,h2,h3⟩
      refine ⟨h2,?_⟩
      apply Nat.le_antisymm
      · have hlt : unitAt i*q^j<(t+1)*W := by omega
        have hh: unitAt i*q^j/W<t+1 := (Nat.div_lt_iff_lt_mul hW).2 hlt
        omega
      · exact (Nat.le_div_iff_mul_le hW).2 h1
    · rintro ⟨h1,h2⟩
      refine ⟨(Nat.le_div_iff_mul_le hW).1 (by omega),h1,?_⟩
      have hh : unitAt i*q^j/W<t+1 := by omega
      have hlt := (Nat.div_lt_iff_lt_mul hW).1 hh
      omega
  by_cases h : unitAt i*q^j≤240000 ∧ slot (unitAt i*q^j)=t
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun x=>h (he.mp x)),if_neg h]

/-- Sparse source interval length. This is a *certificate computation*
optimization only; the actual v truncation bound is unchanged. -/
theorem sparse_interval_length (q j t : Nat) (hq : 31≤q) (hj : 0<j) :
    min (240000/q^j) (((t+1)*W-1)/q^j)+1-
        ceilDiv (t*W) (q^j)≤485 := by
  have hx : 31≤q^j := by
    have hpow:=Nat.pow_le_pow_right (show 1≤q from by omega) (show 1≤j from by omega)
    exact Nat.le_trans hq (by simpa using hpow)
  have hxpos : 0<q^j := by omega
  let lo:=ceilDiv (t*W) (q^j)
  let hi:=min (240000/q^j) (((t+1)*W-1)/q^j)
  change hi+1-lo≤485
  have h1 : t*W≤lo*q^j := by
    rw [Nat.mul_comm lo (q^j)]
    exact ceil_ge (t*W) (q^j) hxpos
  have h2 : hi*q^j≤(t+1)*W-1 := by
    apply (Nat.le_div_iff_mul_le hxpos).1
    exact Nat.min_le_right _ _
  by_cases h : hi+1-lo≤485
  · exact h
  · have h3 : lo+485≤hi := by omega
    have h4:=Nat.mul_le_mul_right (q^j) h3
    rw [Nat.add_mul] at h4
    have h5 : 15035≤485*q^j := Nat.mul_le_mul_left 485 hx
    rw [Nat.add_one_mul] at h2
    unfold W at h1 h2
    omega

#print axioms ceil_le_iff
#print axioms sparse_survive_digit
#print axioms sparse_interval_length
#print axioms unitAt_unit
#print axioms oneLane_digit
#print axioms interval_mask_digit
end EP273.SparseRouteMasks

import SignedFoldedVector
namespace EP273.SignedFoldedGuard
open EP273.SignedFoldedVector EP273.SignedFoldedFiber EP273.SignedFoldedFast EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.Reduction EP273.FiniteFiberCounts EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def guardOne (z d b:Nat) : Bool := ((z+(8388607-b)*geom d)&&&(8388608*geom d))==0
def guardTwo (z d b rep:Nat) : Bool :=
  ((z+(8388607-b)*geom d)&&&(8388608*geom d)&&&((8388608*geom d)^^^(8388608*B^rep)))==0
theorem guard_bit (d r b:Nat) (f:Nat→Nat) (hr:r<d) (hb:b≤8388607)
    (hf:∀j<d,f j≤8388607) :
    (pack d f+(8388607-b)*geom d).testBit (24*r+23)=decide (b<f r) := by
  rw [geom_eq,←pack_const_mul]
  rw [←pack_add,packed_guard_bit d r _ hr]
  · congr 1;apply propext;omega
  · intro j hj
    have h:=hf j hj
    unfold B;omega
theorem guardOne_sound (d b:Nat) (f:Nat→Nat) (hb:b≤8388607) (hf:∀j<d,f j≤8388607)
    (h:guardOne (pack d f) d b=true) : ∀r<d,f r≤b := by
  intro r hr
  have h0:(pack d f+(8388607-b)*geom d)&&&(8388608*geom d)=0:=of_decide_eq_true (by simpa [guardOne] using h)
  have ht:=congrArg (fun z:Nat=>z.testBit (24*r+23)) h0
  change (((pack d f+(8388607-b)*geom d)&&&(8388608*geom d)).testBit (24*r+23))=(0:Nat).testBit (24*r+23) at ht
  rw [Nat.testBit_and,guard_bit d r b f hr hb hf,guard_const d r hr] at ht
  simp at ht
  omega
theorem guardTwo_sound (d b rep:Nat) (f:Nat→Nat) (hb:b≤8388607) (hf:∀j<d,f j≤8388607)
    (h:guardTwo (pack d f) d b rep=true) : ∀r<d,r≠rep→f r≤b := by
  intro r hr hn
  have h0:(pack d f+(8388607-b)*geom d)&&&(8388608*geom d)&&&((8388608*geom d)^^^(8388608*B^rep))=0:=of_decide_eq_true (by simpa [guardTwo] using h)
  have ht:=congrArg (fun z:Nat=>z.testBit (24*r+23)) h0
  change (((pack d f+(8388607-b)*geom d)&&&(8388608*geom d)&&&((8388608*geom d)^^^(8388608*B^rep))).testBit (24*r+23))=(0:Nat).testBit (24*r+23) at ht
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,guard_bit d r b f hr hb hf,guard_const d r hr,single_guard_bit r rep hn] at ht
  simp at ht
  omega

def shapeOK (P d:Nat) (ts:List STerm) : Bool :=
  decide (0<d∧d∣P∧P/d<B) && ts.all (fun t=>decide (valid t.c∧foldShape P t.c.m d))
def upperOK (P d z top second rep:Nat) : Bool :=
  decide (rep<d∧second≤top) &&
  if P/d≤8388607 && top≤8388607 then guardOne z d top && guardTwo z d second rep
  else (List.range d).all (fun r=>decide (z/B^r%B≤top∧(r≠rep→z/B^r%B≤second)))
def vectorGuardOK (P packed d:Nat) (ts:List STerm) (z top second rep:Nat) : Bool :=
  shapeOK P d ts && decide (groupVector P packed d ts=Int.ofNat z) && upperOK P d z top second rep

theorem upperOK_sound (P d z top second rep:Nat) (f:Nat→Nat) (hf:∀r<d,f r≤P/d)
    (hB:P/d<B) (hz:z=pack d f) (h:upperOK P d z top second rep=true) :
    ∀r<d,f r≤top∧(r≠rep→f r≤second) := by
  simp only [upperOK,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases he:P/d≤8388607∧top≤8388607
  ·
    rw [if_pos he] at h
    have hg:=Bool.and_eq_true_iff.mp h.2
    rw [hz] at hg
    intro r hr
    have hf':∀r<d,f r≤8388607:=fun r hr=>Nat.le_trans (hf r hr) he.1
    exact ⟨guardOne_sound d top f he.2 hf' hg.1 r hr,guardTwo_sound d second rep f (by omega) hf' hg.2 r hr⟩
  ·
    rw [if_neg he] at h
    intro r hr
    have hh:=of_decide_eq_true (List.all_eq_true.mp h.2 r (List.mem_range.mpr hr))
    rwa [hz,pack_digit d f (fun r hr=>Nat.lt_of_le_of_lt (hf r hr) hB) r hr] at hh

theorem vectorGuardOK_sound (P mask packed d:Nat) (ts:List STerm) (z top second rep:Nat)
    (hp:encode H mask=packed) (h:vectorGuardOK P packed d ts z top second rep=true)
    (as:List Cylinder) (qss:List (List (Option Cylinder))) (hr:replay as qss initial=some ts) :
    (∀r<d,actualFiber P mask d r as≤top ∧ (r≠rep→actualFiber P mask d r as≤second)) ∧
    ∀r<d,z/B^r%B=actualFiber P mask d r as := by
  simp only [vectorGuardOK,shapeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha:=h.1.1.1
  have hs:∀t∈ts,valid t.c∧foldShape P t.c.m d:=fun t ht=>of_decide_eq_true (List.all_eq_true.mp h.1.1.2 t ht)
  have hh:=groupVector_actual P mask packed d ts hp ha.1 hs as qss hr
  have hz:z=pack d (fun r=>actualFiber P mask d r as):=Int.ofNat.inj (h.1.2.symm.trans hh)
  have hbound:∀r<d,actualFiber P mask d r as≤P/d:=fun r hr=>actualFiber_bound P mask d r as ha.1 ha.2.1 hr
  refine ⟨upperOK_sound P d z top second rep _ hbound ha.2.2 hz h.2,?_⟩
  intro r hr
  rw [hz,pack_digit d _ (fun r hr=>Nat.lt_of_le_of_lt (hbound r hr) ha.2.2) r hr]
end EP273.SignedFoldedGuard
#print axioms EP273.SignedFoldedGuard.vectorGuardOK_sound

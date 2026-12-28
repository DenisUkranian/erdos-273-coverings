import SignedFoldedFast
namespace EP273.PackedLaneVector
open EP273.WidePackedProjection EP273.WidePackedState
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pack_scale (n k:Nat) (f:Nat→Nat) : pack n (fun i=>k*f i)=k*pack n f := by
  induction n generalizing f with
  | zero=>simp [pack]
  | succ n ih=>simp only [pack,ih,Nat.mul_add];ac_rfl
theorem pack_repeated (m k:Nat) (f:Nat→Nat) (hm:0<m) :
    pack (m*k) (fun i=>f (i%m))=pack m (fun i=>f (i%m))*repeatFactor m k := by
  induction k with
  | zero=>simp [pack,repeatFactor]
  | succ k ih=>
    rw [show m*(k+1)=m+m*k by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm],pack_split]
    have hf:(fun i=>f ((m+i)%m))=(fun i=>f (i%m)):=by
      funext i;rw [Nat.add_comm m i,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    rw [hf,ih,repeatFactor,Nat.mul_add,Nat.mul_one];ac_rfl
theorem pack_repeat (d h:Nat) (f:Nat→Nat) (hh:0<h) (hd:h∣d) :
    pack h f*((B^d-1)/(B^h-1))=pack d (fun i=>f (i%h)) := by
  obtain ⟨k,hk⟩:=hd
  rw [hk,←repeat_factor_eq h k hh,pack_repeated h k f hh]
  have he:pack h f=pack h (fun i=>f (i%h)):=by apply pack_congr;intro i hi;rw [Nat.mod_eq_of_lt hi]
  rw [←he]
theorem pack_bit_lane (n:Nat) (f:Nat→Nat) (hf:∀i<n,f i<B) (i j:Nat) (hi:i<n) (hj:j<24) :
    (pack n f).testBit (24*i+j)=(f i).testBit j := by
  have h:=pack_digit n f hf i hi
  have hh:=congrArg (fun z=>z.testBit j) h
  change ((pack n f / B^i)%B).testBit j=(f i).testBit j at hh
  have hb:B=2^24:=rfl
  rw [hb,←Nat.pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at hh
  simpa [hj,Nat.add_comm] using hh
theorem pack_high_bit (n:Nat) (f:Nat→Nat) (hf:∀i<n,f i<B) (j:Nat) (hj:24*n≤j) :
    (pack n f).testBit j=false := by
  have h:=pack_lt n f hf
  have hb:B^n=2^(24*n):=by rw [show B=2^24 by rfl,Nat.pow_mul]
  rw [hb] at h
  have hh:pack n f<2^j:=Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj)
  exact Nat.testBit_lt_two_pow hh
theorem pack_mask (d:Nat) (f:Nat→Nat) (p:Nat→Bool) (hf:∀i<d,f i<B) :
    pack d f &&& ((B-1)*packBits d p)=pack d (fun i=>if p i then f i else 0) := by
  have hm:(B-1)*packBits d p=pack d (fun i=>if p i then B-1 else 0):=by
    unfold packBits
    rw [←pack_scale]
    apply pack_congr
    intro i hi
    cases h:p i <;> simp [h]
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro z
  let i:=z/24
  let j:=z%24
  have hz:z=24*i+j:=by dsimp [i,j];omega
  have hj:j<24:=Nat.mod_lt _ (by decide)
  have hf2:∀i<d,(if p i then B-1 else 0)<B:=by intro i hi;cases e:p i <;> simp [B,e]
  have hf3:∀i<d,(if p i then f i else 0)<B:=by intro i hi;cases e:p i <;> simp [B,e];exact hf i hi
  by_cases hi:i<d
  · rw [hz,Nat.testBit_and,pack_bit_lane d f hf i j hi hj,pack_bit_lane d _ hf2 i j hi hj,pack_bit_lane d _ hf3 i j hi hj]
    cases hp:p i
    · simp [hp]
    · simp only [hp,if_true]
      have hh:(B-1).testBit j=true:=by rw [show B=2^24 by rfl,Nat.testBit_two_pow_sub_one];exact decide_eq_true hj
      simp [hh]
  · have hz':24*d≤z:=by omega
    rw [Nat.testBit_and,pack_high_bit d f hf z hz',pack_high_bit d _ hf3 z hz']
    rfl
end EP273.PackedLaneVector
#print axioms EP273.PackedLaneVector.pack_mask

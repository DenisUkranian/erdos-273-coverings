import WidePackedProjection
import MaskBitset273
import SignedProfileCheck
namespace EP273.WidePackedState
open EP273.RootSmoothReflection EP273.WidePackedProjection EP273.Reduction EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0

def packBits (n : Nat) (f : Nat→Bool) : Nat := pack n (fun i=>if f i then 1 else 0)

theorem bit_lane (n : Nat) (f : Nat→Bool) (i j : Nat) (hi:i<n) (hj:j<24) :
    (packBits n f).testBit (24*i+j)=(if j=0 then f i else false) := by
  have he:2^(24*i)=B^i:=by rw [Nat.pow_mul];rfl
  have hdiv:=Nat.testBit_div_two_pow (n:=24*i) (packBits n f) j
  rw [he] at hdiv
  have hmod:=Nat.testBit_mod_two_pow (packBits n f/B^i) 24 j
  have hB:2^24=B:=rfl
  rw [hB] at hmod
  simp only [hj,decide_true,Bool.true_and] at hmod
  rw [show 24*i+j=j+24*i by omega,←hdiv,←hmod]
  unfold packBits
  rw [pack_digit n (fun x=>if f x then 1 else 0) (by intro x hx;cases h:f x <;> simp [h,B]) i hi]
  cases h:f i
  · simp [h]
  · by_cases hz:j=0
    · subst j;decide
    · have hh:(1:Nat).testBit j=false:=by
        cases h':(1:Nat).testBit j
        · rfl
        · exact False.elim (hz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h'))
      simp [h,hz,hh]

theorem bit_beyond (n : Nat) (f : Nat→Bool) (i : Nat) (hi:24*n≤i) : (packBits n f).testBit i=false := by
  apply Nat.testBit_lt_two_pow
  have h:=pack_lt n (fun x=>if f x then 1 else 0) (by intro x hx;cases e:f x <;> simp [e,B])
  have hb:B^n=2^(24*n):=by rw [Nat.pow_mul];rfl
  rw [hb] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)

theorem packBits_and (n : Nat) (f g : Nat→Bool) :
    packBits n f &&& packBits n g=packBits n (fun x=>f x&&g x) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  let i:=t/24;let j:=t%24
  have hdecomp:t=24*i+j:=by have h:=Nat.mod_add_div t 24;dsimp [i,j];omega
  have hj:j<24:=Nat.mod_lt _ (by decide)
  by_cases hi:i<n
  · rw [hdecomp,bit_lane n f i j hi hj,bit_lane n g i j hi hj,bit_lane n (fun x=>f x&&g x) i j hi hj]
    by_cases hz:j=0 <;> simp [hz]
  · have ht:24*n≤t:=by dsimp [i] at hi;omega
    rw [bit_beyond n f t ht,bit_beyond n g t ht,bit_beyond n (fun x=>f x&&g x) t ht]
    rfl

theorem packBits_xor (n : Nat) (f g : Nat→Bool) :
    packBits n f ^^^ packBits n g=packBits n (fun x=>Bool.xor (f x) (g x)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor]
  let i:=t/24;let j:=t%24
  have hdecomp:t=24*i+j:=by have h:=Nat.mod_add_div t 24;dsimp [i,j];omega
  have hj:j<24:=Nat.mod_lt _ (by decide)
  by_cases hi:i<n
  · rw [hdecomp,bit_lane n f i j hi hj,bit_lane n g i j hi hj,bit_lane n (fun x=>Bool.xor (f x) (g x)) i j hi hj]
    by_cases hz:j=0 <;> simp [hz]
  · have ht:24*n≤t:=by dsimp [i] at hi;omega
    rw [bit_beyond n f t ht,bit_beyond n g t ht,bit_beyond n (fun x=>Bool.xor (f x) (g x)) t ht]
    rfl

theorem packBits_true (n : Nat) : packBits n (fun _=>true)=geom n := by
  unfold packBits
  rw [geom_eq]
  rfl

theorem packBits_not (n : Nat) (f : Nat→Bool) : geom n ^^^ packBits n f=packBits n (fun x=> !(f x)) := by
  rw [←packBits_true,packBits_xor]
  congr 1
  funext x
  cases h:f x <;> simp [h]

def repeatFactor (m : Nat) : Nat→Nat
  | 0=>0
  | k+1=>1+B^m*repeatFactor m k

theorem repeat_factor (m k : Nat) (hm:0<m) : repeatFactor m k*(B^m-1)=B^(m*k)-1 := by
  induction k with
  | zero=>simp [repeatFactor]
  | succ k ih=>
    simp only [repeatFactor,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,Nat.mul_succ,Nat.pow_add]
    have h1:0<B^m:=Nat.pow_pos (by decide)
    have h2:0<B^(m*k):=Nat.pow_pos (by decide)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (B^(m*k)) (B^m)]
    have hle:B^m≤B^m*B^(m*k):=by simpa using Nat.mul_le_mul_left (B^m) h2
    omega

theorem repeat_factor_eq (m k : Nat) (hm:0<m) : repeatFactor m k=(B^(m*k)-1)/(B^m-1) := by
  rw [←repeat_factor m k hm,Nat.mul_div_cancel]
  have h:B^m>1:=by have hh:=Nat.pow_le_pow_right (show 0<B by decide) hm;change B^1≤B^m at hh;change 16777216≤B^m at hh;omega
  omega

theorem pack_periodic (m k : Nat) (f : Nat→Bool) (hm:0<m) :
    packBits (m*k) (fun i=>f (i%m))=packBits m (fun i=>f (i%m))*repeatFactor m k := by
  induction k with
  | zero=>simp [repeatFactor,packBits,pack]
  | succ k ih=>
    rw [show m*(k+1)=m+m*k by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]]
    unfold packBits at *
    rw [pack_split]
    have hf:(fun i=>if f ((m+i)%m) then 1 else 0)=(fun i=>if f (i%m) then 1 else 0) := by
      funext i;rw [Nat.add_comm m i,Nat.add_mod, Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    rw [hf,ih,repeatFactor,Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem pack_zero (m:Nat) : pack m (fun _=>0)=0 := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [pack,ih]

theorem pack_single (m r : Nat) (hr:r<m) : packBits m (fun i=>decide (i=r))=B^r := by
  induction m generalizing r with
  | zero=>omega
  | succ m ih=>
    cases r with
    | zero=>
      unfold packBits
      simp only [pack,decide_true,if_true,Nat.pow_zero]
      have h:(fun i:Nat=>if decide (i+1=0) then 1 else 0)=(fun _=>0) := by funext i;simp
      rw [h,pack_zero];simp
    | succ r=>
      have hh:=ih r (by omega)
      unfold packBits at hh ⊢
      simp only [pack]
      have h:(fun i:Nat=>if decide (i+1=r+1) then (1:Nat) else 0)=(fun i=>if decide (i=r) then 1 else 0):=by funext i;simp
      rw [h,hh,Nat.pow_succ];simp [Nat.mul_comm]

def packedBlock (L m r : Nat) : Nat := B^r*((B^L-1)/(B^m-1))

theorem packedBlock_eq (L m r : Nat) (hm:0<m) (hd:m∣L) (hr:r<m) :
    packedBlock L m r=packBits L (fun x=>decide (x%m=r)) := by
  obtain ⟨k,hk⟩:=hd
  rw [hk,packedBlock,←repeat_factor_eq m k hm]
  have hp:=pack_periodic m k (fun x=>decide (x=r)) hm
  rw [hp]
  have he:packBits m (fun i=>decide (i%m=r))=packBits m (fun i=>decide (i=r)):=by
    unfold packBits
    apply pack_congr
    intro i hi
    simp [Nat.mod_eq_of_lt hi]
  rw [he,pack_single m r hr]

def packedLive (L : Nat) : List (Nat×Nat)→Nat
  | []=>geom L
  | a::as=>packedLive L as &&& (geom L ^^^ packedBlock L a.1 a.2)

theorem packedLive_eq (L : Nat) (cs : List (Nat×Nat))
    (hc:∀ a∈cs,0<a.1 ∧ a.1∣L ∧ a.2<a.1) : packedLive L cs=encode L (liveMask L cs) := by
  have h : packedLive L cs=packBits L (fun x=>!(cs.any (fun a=>decide (x%a.1=a.2)))) := by
    induction cs with
    | nil=>simp only [packedLive,List.any_nil,Bool.not_false];symm;exact packBits_true L
    | cons a as ih=>
      have ha:=hc a (by simp)
      rw [packedLive,ih (fun b hb=>hc b (by simp [hb])),packedBlock_eq L a.1 a.2 ha.1 ha.2.1 ha.2.2,packBits_not,packBits_and]
      congr 1
      funext x
      simp only [List.any_cons]
      cases h:decide (x%a.1=a.2) <;> cases h':as.any (fun a=>decide (x%a.1=a.2)) <;> simp [h,h']
  rw [h,encode_pack]
  unfold packBits
  apply pack_congr
  intro x hx
  have he:(liveMask L cs).testBit x=true ↔ !(cs.any (fun a=>decide (x%a.1=a.2)))=true := by
    rw [liveMask_bit]
    have he' : cs.any (fun a=>decide (x%a.1=a.2))=true ↔ HalfCovered cs x := by
      simp only [List.any_eq_true,decide_eq_true_eq,HalfCovered,HalfHits]
      constructor
      · rintro ⟨a,ha,e⟩;exact ⟨a,ha,by rw [e,Nat.mod_eq_of_lt (hc a ha).2.2]⟩
      · rintro ⟨a,ha,e⟩;rw [Nat.mod_eq_of_lt (hc a ha).2.2] at e;exact ⟨a,ha,e⟩
    simp only [hx,true_and]
    by_cases h:cs.any (fun a=>decide (x%a.1=a.2))=true
    · have hc':HalfCovered cs x:=he'.mp h
      simp [h,hc']
    · have hc':¬HalfCovered cs x:=fun hhh=>h (he'.mpr hhh)
      have hfalse:cs.any (fun a=>decide (x%a.1=a.2))=false:=by cases e:cs.any (fun a=>decide (x%a.1=a.2)) <;> simp_all
      simp [hfalse,hc']
  unfold bitVal
  cases hb:(liveMask L cs).testBit x <;> cases hq:!(cs.any (fun a=>decide (x%a.1=a.2))) <;> simp_all
end EP273.WidePackedState
#print axioms EP273.WidePackedState.packedLive_eq

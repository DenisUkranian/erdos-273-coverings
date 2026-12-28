import RootSmoothReflection
namespace EP273.WidePackedProjection
open EP273.RootSmoothReflection
set_option autoImplicit false

def B : Nat := 16777216

def pack : Nat→(Nat→Nat)→Nat
| 0,_=>0
| n+1,f=>f 0+B*pack n (fun i=>f (i+1))

def encode : Nat→Nat→Nat
| 0,_=>0
| n+1,x=>x%2+B*encode n (x/2)

theorem encode_pack (n x : Nat) : encode n x=pack n (bitVal x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [encode,pack,ih]
    have h0 := bitVal_shift x 0
    simp at h0
    rw [h0]
    have hfun : bitVal (x/2)=(fun i=>bitVal x (i+1)) := by
      funext i
      have he : (x/2).testBit i=x.testBit (i+1) := by simpa using (Nat.testBit_div_two_pow (n:=1) x i)
      simp [bitVal,he]
    rw [hfun]

theorem pack_add (n : Nat) (f g : Nat→Nat) :
    pack n (fun i=>f i+g i)=pack n f+pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack,ih,Nat.mul_add]
    omega

theorem pack_congr (n : Nat) (f g : Nat→Nat) (h : ∀ i<n,f i=g i) : pack n f=pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega),ih _ _ (fun i hi=>h (i+1) (by omega))]

theorem pack_split (a b : Nat) (f : Nat→Nat) :
    pack (a+b) f=pack a f+B^a*pack b (fun i=>f (a+i)) := by
  induction a generalizing f with
  | zero => simp [pack]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [pack,ih,Nat.pow_succ,Nat.mul_add]
    have hfun : (fun i=>f (a+i+1))=(fun i=>f (a+1+i)) := by funext i; congr 1; omega
    rw [hfun]
    ac_rfl

theorem pack_lt (n : Nat) (f : Nat→Nat) (h : ∀ i<n,f i<B) : pack n f<B^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hz := ih (fun i=>f (i+1)) (fun i hi=>h (i+1) (by omega))
    have h0 := h 0 (by omega)
    have hh := Nat.mul_le_mul_left B (show pack n (fun i=>f (i+1))+1≤B^n by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    simp only [pack,Nat.pow_succ]
    rw [Nat.mul_comm (B^n) B]
    omega

theorem pack_digit (n : Nat) (f : Nat→Nat) (h : ∀ i<n,f i<B) (r : Nat) (hr : r<n) :
    pack n f / B^r % B=f r := by
  induction n generalizing f r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero =>
      simp only [pack,Nat.pow_zero,Nat.div_one]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ r =>
      rw [pack,Nat.pow_succ,Nat.mul_comm (B^r) B,←Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by decide : 0<B),Nat.div_eq_of_lt (h 0 (by omega)),Nat.zero_add]
      exact ih _ (fun i hi=>h (i+1) (by omega)) r (by omega)

def countLane (n d mask r : Nat) := strideSum n d mask r

theorem strideSum_le (n d mask r : Nat) : strideSum n d mask r≤n := by
  induction n generalizing r with
  | zero => simp [strideSum]
  | succ n ih =>
    simp only [strideSum]
    have h0 : bitVal mask r≤1 := by unfold bitVal; split <;> decide
    have hh := ih (r+d)
    omega

def foldPacked (n d mask : Nat) : Nat := pack d (countLane n d mask)

theorem bitVal_le (mask i : Nat) : bitVal mask i≤1 := by unfold bitVal; split <;> decide

theorem strideSum_shift (n d mask i : Nat) :
    strideSum n d mask (i+d)=strideSum n d (mask>>>d) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [strideSum,bitVal,Nat.testBit_shiftRight]
    rw [show d+i=i+d by omega]
    rw [ih (i+d)]

theorem foldPack_succ (n d mask : Nat) :
    foldPacked (n+1) d mask=encode d mask+foldPacked n d (mask>>>d) := by
  unfold foldPacked
  rw [encode_pack,←pack_add]
  apply pack_congr
  intro i hi
  simp only [countLane,strideSum,strideSum_shift]

theorem pack_encode_split (a b mask : Nat) :
    encode (a+b) mask=encode a mask+B^a*encode b (mask>>>a) := by
  simp only [encode_pack,pack_split]
  have hfun : (fun i=>bitVal mask (a+i))=bitVal (mask>>>a) := by funext i; simp [bitVal,Nat.testBit_shiftRight]
  rw [hfun]

theorem modulus_positive (d : Nat) (hd : 0<d) : 0<B^d-1 := by
  have h := Nat.pow_le_pow_right (show 0<B by decide) (show 1≤d by omega)
  have hh : B≤B^d := by simpa using h
  have hb : 3≤B := by decide
  omega

theorem modulus_power_one (d : Nat) (hd : 0<d) : B^d%(B^d-1)=1 := by
  have h := modulus_positive d hd
  have h' : 1<B^d-1 := by
    have hh : B≤B^d := by simpa using Nat.pow_le_pow_right (show 0<B by decide) (show 1≤d by omega)
    have hb : 3≤B := by decide
    omega
  calc
    B^d%(B^d-1)=((B^d-1)+1)%(B^d-1) := by congr 1; omega
    _=1 := by rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h']

theorem fold_mod (n d mask : Nat) (hd : 0<d) :
    encode (n*d) mask % (B^d-1)=foldPacked n d mask%(B^d-1) := by
  induction n generalizing mask with
  | zero =>
    have hz : pack d (fun _=>0)=0 := by
      clear hd
      induction d with
      | zero => rfl
      | succ d ih => simp [pack,ih]
    rw [Nat.zero_mul]
    change 0%(B^d-1)=pack d (fun _=>0)%(B^d-1)
    rw [hz]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*d) d,pack_encode_split,foldPack_succ]
    rw [Nat.add_mod,Nat.mul_mod,modulus_power_one d hd,Nat.one_mul,ih _]
    rw [Nat.add_mod (encode d mask) (foldPacked n d (mask>>>d)),Nat.mod_mod]

/-- Since every lane count < 6350400+1<16777216, the folded packed sum is
strictly smaller than the cyclic modulus 16777216^d−1. -/
theorem foldPacked_lt (n d mask : Nat) (hn : n≤6350400) (hd : 0<d) :
    foldPacked n d mask<B^d-1 := by
  have h0 : ∀ i<d,countLane n d mask i+1<B := by
    intro i hi
    have h := strideSum_le n d mask i
    unfold countLane B; omega
  have hh := pack_lt d (fun i=>countLane n d mask i+1) h0
  rw [pack_add] at hh
  have hp : 0<pack d (fun _=>1) := by
    cases d with
    | zero => omega
    | succ d => simp [pack]; omega
  unfold foldPacked
  omega

theorem fold_exact (n d mask : Nat) (hn : n≤6350400) (hd : 0<d) :
    encode (n*d) mask%(B^d-1)=foldPacked n d mask := by
  rw [fold_mod _ _ _ hd,Nat.mod_eq_of_lt (foldPacked_lt n d mask hn hd)]

#print axioms fold_exact
theorem pack_const_mul (d k : Nat) :
    pack d (fun _=>k)=k*pack d (fun _=>1) := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    simp only [pack,ih,Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem geom_identity (d : Nat) : pack d (fun _=>1)*(B-1)=B^d-1 := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    simp only [pack,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,Nat.pow_succ]
    have h : 0<B^d := Nat.pow_pos (by decide)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm B (B^d)]
    unfold B at *
    omega

def geom (d : Nat) : Nat := (B^d-1)/(B-1)

theorem geom_eq (d : Nat) : geom d=pack d (fun _=>1) := by
  unfold geom
  rw [←geom_identity,Nat.mul_div_cancel _ (by decide : 0<B-1)]

theorem packed_guard_bit (d r : Nat) (f : Nat→Nat) (hr : r<d)
    (hf : ∀ i<d,f i<B) :
    (pack d f).testBit (24*r+23)=decide (8388608≤f r) := by
  have he : 2^(24*r)=B^r := by rw [Nat.pow_mul]; rfl
  have hdiv := Nat.testBit_div_two_pow (n:=24*r) (pack d f) 23
  rw [he] at hdiv
  have hmod := Nat.testBit_mod_two_pow (pack d f / B^r) 24 23
  have hB : 2^24=B := rfl
  rw [hB,pack_digit d f hf r hr] at hmod
  simp only [show 23<24 by decide,decide_true,Bool.true_and] at hmod
  rw [show 24*r+23=23+24*r by omega,←hdiv,←hmod,Nat.testBit_to_div_mod]
  have hh := hf r hr
  have hB' : B=16777216 := rfl
  rw [hB'] at hh
  simp only [show 2^23=8388608 by decide]
  congr 1
  apply propext
  omega

theorem guard_const (d r : Nat) (hr : r<d) :
    (8388608*geom d).testBit (24*r+23)=true := by
  rw [geom_eq,←pack_const_mul,packed_guard_bit d r (fun _=>8388608) hr (by intro i hi; change 8388608<B; decide)]
  decide

theorem guard_fold (n d mask b r : Nat) (hn : n≤6350400) (hb : b≤8388607) (hr : r<d) :
    (foldPacked n d mask+(8388607-b)*geom d).testBit (24*r+23)=decide (b<countLane n d mask r) := by
  rw [geom_eq,←pack_const_mul]
  change (pack d (countLane n d mask)+pack d (fun _=>8388607-b)).testBit _=_
  rw [←pack_add,packed_guard_bit d r _ hr]
  · congr 1; apply propext; omega
  · intro j hj
    have h := strideSum_le n d mask j
    unfold countLane B; omega

theorem single_guard_bit (r s : Nat) (h : r≠s) :
    (8388608*B^s).testBit (24*r+23)=false := by
  have he : 8388608*B^s=2^(24*s+23) := by
    rw [Nat.pow_add,Nat.pow_mul]
    change 8388608*B^s=B^s*8388608
    ac_rfl
  rw [he,Nat.testBit_two_pow]
  simp [show 24*s+23≠24*r+23 by omega]

def packedBoundOne (packed d b : Nat) : Bool :=
  let folded := packed%(B^d-1)
  let g := geom d
  ((folded+(8388607-b)*g) &&& (8388608*g)) == 0

def packedBoundTwo (packed d b rep : Nat) : Bool :=
  let folded := packed%(B^d-1)
  let g := geom d
  ((folded+(8388607-b)*g) &&& (8388608*g) &&& ((8388608*g) ^^^ (8388608*B^rep))) == 0

theorem packedBoundOne_sound (L mask d b : Nat) (hL:L≤6350400) (hd:d∣L) (hd':0<d) (hb:b≤8388607)
    (h:packedBoundOne (encode L mask) d b=true) : ∀ r<d,strideSum (L/d) d mask r≤b := by
  intro r hr
  have hn:L/d≤6350400:=Nat.le_trans (Nat.div_le_self _ _) hL
  have he:L/d*d=L:=Nat.div_mul_cancel hd
  have hf:encode L mask%(B^d-1)=foldPacked (L/d) d mask:=by rw [←fold_exact _ _ _ hn hd',he]
  unfold packedBoundOne at h
  have h0:(encode L mask%(B^d-1)+(8388607-b)*geom d)&&&(8388608*geom d)=0:=by simpa using h
  have ht:=congrArg (fun z:Nat=>z.testBit (24*r+23)) h0
  simp only at ht
  rw [hf,Nat.testBit_and,guard_const d r hr,guard_fold _ _ _ _ _ hn hb hr] at ht
  simp only [Bool.and_true,Nat.zero_testBit,decide_eq_false_iff_not] at ht
  exact Nat.le_of_not_gt ht

theorem packedBoundTwo_sound (L mask d b rep : Nat) (hL:L≤6350400) (hd:d∣L) (hd':0<d) (hb:b≤8388607)
    (h:packedBoundTwo (encode L mask) d b rep=true) : ∀ r<d,r≠rep→strideSum (L/d) d mask r≤b := by
  intro r hr hne
  have hn:L/d≤6350400:=Nat.le_trans (Nat.div_le_self _ _) hL
  have he:L/d*d=L:=Nat.div_mul_cancel hd
  have hf:encode L mask%(B^d-1)=foldPacked (L/d) d mask:=by rw [←fold_exact _ _ _ hn hd',he]
  unfold packedBoundTwo at h
  have h0:(encode L mask%(B^d-1)+(8388607-b)*geom d)&&&(8388608*geom d)&&&((8388608*geom d)^^^(8388608*B^rep))=0:=by simpa using h
  have ht:=congrArg (fun z:Nat=>z.testBit (24*r+23)) h0
  simp only at ht
  rw [hf,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,guard_const d r hr,single_guard_bit r rep hne,guard_fold _ _ _ _ _ hn hb hr] at ht
  simp only [Bool.xor_false,Bool.and_true,Nat.zero_testBit,decide_eq_false_iff_not] at ht
  exact Nat.le_of_not_gt ht

theorem packed_exactDigit (L mask d r : Nat) (hL:L≤6350400) (hd:d∣L) (hd':0<d) (hr:r<d) :
    (encode L mask%(B^d-1))/B^r%B=strideSum (L/d) d mask r := by
  have hn:L/d≤6350400:=Nat.le_trans (Nat.div_le_self _ _) hL
  have he:L/d*d=L:=Nat.div_mul_cancel hd
  have hf:=fold_exact (L/d) d mask hn hd'
  rw [he] at hf
  rw [hf]
  unfold foldPacked
  rw [pack_digit d (countLane (L/d) d mask) (fun i hi=>by have h:=strideSum_le (L/d) d mask i;unfold countLane B;omega) r hr]
  rfl
end EP273.WidePackedProjection
#print axioms EP273.WidePackedProjection.packedBoundOne_sound
#print axioms EP273.WidePackedProjection.packedBoundTwo_sound

import ConditionalHinge

/-! Exact modular prime eligibility gate.  We prove the Fermat property
from the permutation of nonzero residues, rather than assuming an
unproved primality oracle or a machine powmod implementation. -/
namespace EP273.PrefixGate
open EP273.ConditionalHinge
set_option autoImplicit false

def Prime (p : Nat) : Prop := 2≤p ∧ ∀ d : Nat,d∣p → d=1∨d=p

theorem prime_gcd (p x : Nat) (hp : Prime p) (hx : 0<x) (hlt : x<p) :
    Nat.gcd p x=1 := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with h|h
  · exact h
  · have hh := Nat.le_of_dvd hx (Nat.gcd_dvd_right p x)
    omega

theorem mod_eq_dvd_diff (x y p : Nat) (h : x%p=y%p) : p∣x-y := by
  have hx := Nat.div_add_mod x p
  have hy := Nat.div_add_mod y p
  refine ⟨x/p-y/p,?_⟩
  rw [Nat.mul_sub]
  omega

theorem dvd_cancel (p a b : Nat) (hg : Nat.gcd p b=1) (h : p∣a*b) :
    p∣a := by
  rw [Nat.mul_comm] at h
  have hh := (Nat.dvd_gcd_mul_iff_dvd_mul (k:=p) (n:=b) (m:=a)).2 h
  simpa [hg] using hh

theorem mod_mul_cancel_small (p a b k : Nat)
    (ha : a<p) (hb : b<p) (hg : Nat.gcd p k=1)
    (h : (a*k)%p=(b*k)%p) : a=b := by
  have h1 := mod_eq_dvd_diff (a*k) (b*k) p h
  have h2 := mod_eq_dvd_diff (b*k) (a*k) p h.symm
  rw [← Nat.sub_mul] at h1 h2
  have hd1 := dvd_cancel p (a-b) k hg h1
  have hd2 := dvd_cancel p (b-a) k hg h2
  by_cases hn : a=b
  · exact hn
  · by_cases hh : a<b
    · have hl : 0<b-a := by omega
      have hle := Nat.le_of_dvd hl hd2
      omega
    · have hl : 0<a-b := by omega
      have hle := Nat.le_of_dvd hl hd1
      omega

theorem mod_mul_cancel (p a b k : Nat) (hp : 0<p) (hg : Nat.gcd p k=1)
    (h : (a*k)%p=(b*k)%p) : a%p=b%p := by
  apply mod_mul_cancel_small p (a%p) (b%p) k (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hg
  rw [Nat.mul_mod (a%p) k p,Nat.mul_mod (b%p) k p,Nat.mod_mod,Nat.mod_mod]
  rw [Nat.mul_mod a k p,Nat.mul_mod b k p] at h
  exact h

theorem nodup_map_inj (xs : List Nat) (f : Nat→Nat) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs,∀ y ∈ xs,f x=f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨y,hy,he⟩
      have hh := hi y (by simp [hy]) x (by simp) he
      exact hn.1 (hh ▸ hy)
    · exact ih hn.2 (fun y hy z hz h => hi y (by simp [hy]) z (by simp [hz]) h)

theorem perm_of_nodup_subset_len (xs ys : List Nat)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hs : ∀ x ∈ xs,x ∈ ys) (hl : xs.length=ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have hh : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst ys
    exact List.Perm.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    have hm : x∈ys := hs x (by simp)
    have hs' : ∀ z∈xs,z∈ys.erase x := by
      intro z hz
      have hn : z≠x := by
        intro he
        exact hx.1 (he ▸ hz)
      exact (hy.mem_erase_iff).2 ⟨hn,hs z (by simp [hz])⟩
    have hl' : xs.length=(ys.erase x).length := by
      rw [List.length_erase_of_mem hm]
      simp only [List.length_cons] at hl
      omega
    have pp := ih (ys.erase x) hx.2 (hy.erase x) hs' hl'
    exact (List.Perm.cons x pp).trans (List.perm_cons_erase hm).symm

def prod : List Nat→Nat
  | []=>1
  | x::xs=>x*prod xs

theorem perm_prod (xs ys : List Nat) (h : xs.Perm ys) : prod xs=prod ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [prod,ih]
  | swap x y xs => simp [prod,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  | trans h1 h2 h1i h2i => exact h1i.trans h2i

theorem product_mod (xs : List Nat) (p : Nat) :
    prod (xs.map (fun x => x%p))%p=prod xs%p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,prod]
    rw [Nat.mul_mod (x%p) (prod (xs.map (fun x => x%p))) p,Nat.mod_mod,ih,
      ← Nat.mul_mod]

theorem product_map_mul (xs : List Nat) (a : Nat) :
    prod (xs.map (fun x => a*x))=a^xs.length*prod xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp [prod,ih,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem gcd_product (xs : List Nat) (p : Nat)
    (h : ∀ x∈xs,Nat.gcd p x=1) : Nat.gcd p (prod xs)=1 := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp only [prod]
    have hx := h x (by simp)
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one hx]
    exact ih (fun y hy => h y (by simp [hy]))

/-- A complete arithmetic proof of Fermat's little theorem for an
arbitrary nonzero residue multiplier, from finite permutations. -/
theorem fermat (p a : Nat) (hp : Prime p) (ha : 0<a) (hal : a<p) :
    a^(p-1)%p=1 := by
  let xs := List.range' 1 (p-1)
  let f := fun x : Nat => (x*a)%p
  have hpp : 0<p := by have := hp.1; omega
  have hs (x : Nat) : x∈xs ↔ 0<x ∧ x<p := by
    dsimp [xs]
    rw [List.mem_range'_1]
    have := hp.1
    omega
  have gca := prime_gcd p a hp ha hal
  have hmapx (x : Nat) (hx : x∈xs) : f x∈xs := by
    rw [hs]
    have hx0 := (hs x).1 hx
    have hh : ¬p∣x*a := by
      intro hd
      have hxdiv := dvd_cancel p x a gca hd
      have hl := Nat.le_of_dvd hx0.1 hxdiv
      omega
    exact ⟨Nat.emod_pos_of_not_dvd hh,Nat.mod_lt _ hpp⟩
  have hnd : xs.Nodup := List.nodup_range'
  have hndm : (xs.map f).Nodup := nodup_map_inj xs f hnd (by
    intro x hx y hy h
    exact mod_mul_cancel_small p x y a ((hs x).1 hx).2 ((hs y).1 hy).2 gca h)
  have hperm : (xs.map f).Perm xs :=
    perm_of_nodup_subset_len _ _ hndm hnd (by
      intro y hy
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hy
      rw [←he]
      exact hmapx x hx) (by simp)
  have hprod := perm_prod _ _ hperm
  have hm : prod (xs.map f)%p = (a^xs.length*prod xs)%p := by
    have he : xs.map f = (xs.map (fun x => a*x)).map (fun x => x%p) := by
      simp [f,List.map_map,Function.comp_def,Nat.mul_comm]
    rw [he,product_mod,product_map_mul]
  have hf : (a^xs.length*prod xs)%p=(1*prod xs)%p := by
    rw [←hm,hprod,Nat.one_mul]
  have hg : Nat.gcd p (prod xs)=1 :=
    gcd_product xs p (fun x hx => prime_gcd p x hp ((hs x).1 hx).1 ((hs x).1 hx).2)
  have ht := mod_mul_cancel p (a^xs.length) 1 (prod xs) hpp hg hf
  have hl : xs.length=p-1 := by simp [xs]
  rw [hl,Nat.mod_eq_of_lt (by have := hp.1; omega : 1<p)] at ht
  exact ht

/-- The modular evaluation of a binary exponent's bits, left to right.
A linear helper is not hidden in the certificate checker. -/
def bitValue : List Bool→Nat→Nat
  | [], a => a
  | b::bs, a => bitValue bs (2*a+(if b then 1 else 0))

def modBits (a m : Nat) : List Bool→Nat→Nat
  | [], r => r%m
  | b::bs,r => modBits a m bs (((r*r)*(if b then a else 1))%m)

theorem modBits_sound (a m : Nat) (bits : List Bool) (e : Nat) (r : Nat)
    (hr : r%m=a^e%m) :
    modBits a m bits r = a^(bitValue bits e)%m := by
  induction bits generalizing e r with
  | nil => exact hr
  | cons b bs ih =>
    simp only [modBits,bitValue]
    apply ih
    rw [Nat.mod_mod]
    have hm1 : (r*r)%m=(a^e*a^e)%m := by
      rw [Nat.mul_mod r r m,hr,Nat.mul_mod (a^e) (a^e) m]
    cases b
    · simp only [Bool.false_eq_true,if_false,Nat.mul_one,Nat.add_zero]
      rw [hm1,←Nat.pow_add,Nat.two_mul]
    · simp only [if_true]
      rw [Nat.mul_mod (r*r) a m,hm1,←Nat.pow_add,←Nat.mul_mod,Nat.two_mul,Nat.pow_succ]

/-- A power certificate supplies MSB-first bits whose exact integer
value is n-1; the small modular accumulator is independently recomputed. -/
def fermatCheck (n : Nat) (bits : List Bool) : Bool :=
  decide (bitValue bits 0=n-1) && decide (modBits 2 n bits 1=1)

theorem fermatCheck_accept (n : Nat) (bits : List Bool) (hn : Prime n)
    (h3 : 2<n) (hbits : bitValue bits 0=n-1) :
    fermatCheck n bits=true := by
  have hf := fermat n 2 hn (by decide) h3
  have ht := modBits_sound 2 n bits 0 1 (by simp)
  rw [hbits,hf] at ht
  simp [fermatCheck,hbits,ht]

/-- Any supplied list of proper trial divisors is safe. The exact
wheel gate in the source uses [3,5,7,11,13,17,19,23] and, optionally,
additional prime integers through 127. -/
def trialGate (n : Nat) (ds : List Nat) : Bool :=
  ds.all (fun d => decide (n%d≠0))

theorem trialGate_prime (n : Nat) (ds : List Nat) (hp : Prime n)
    (hr : ∀ d∈ds,1<d ∧ d<n) : trialGate n ds=true := by
  unfold trialGate
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  intro h
  rcases hp.2 d (Nat.dvd_of_mod_eq_zero h) with h|h
  · have hh := (hr d hd).1
    omega
  · have hh := (hr d hd).2
    omega

def wheelBase : List Nat := [3,5,7,11,13,17,19,23]
def trialMore : List Nat := [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

def sourceGate (n d : Nat) (bits : List Bool) : Bool :=
  trialGate n wheelBase &&
    (if d≤4000000 ∧ n<2^63 then
      trialGate n (trialMore.filter (fun k => decide (k<n))) && fermatCheck n bits
    else true)

theorem sourceGate_accept (n d : Nat) (bits : List Bool) (hp : Prime n)
    (hn : 23<n) (hbits : bitValue bits 0=n-1) :
    sourceGate n d bits=true := by
  have hw : trialGate n wheelBase=true := by
    apply trialGate_prime n wheelBase hp
    intro j hj
    simp [wheelBase] at hj
    rcases hj with h|h|h|h|h|h|h|h <;> omega
  unfold sourceGate
  simp only [hw,Bool.true_and]
  split
  next h =>
    have ht : trialGate n (trialMore.filter (fun k => decide (k<n)))=true := by
      apply trialGate_prime n _ hp
      intro k hk
      have hh := List.mem_filter.mp hk
      have hlt : k<n := of_decide_eq_true hh.2
      have hmem := hh.1
      simp [trialMore] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    rw [ht,fermatCheck_accept n bits hp (by omega) hbits]
    rfl
  next => rfl

/-- Count upper bound for all eligible rows, without asserting
Fermat acceptance implies primality. -/
theorem gate_count_upper {α : Type} (xs : List α) (eligible gate : α→Bool)
    (h : ∀ x∈xs,eligible x=true → gate x=true) :
    wt xs (fun x => if eligible x then 1 else 0)≤
      wt xs (fun x => if gate x then 1 else 0) := by
  apply wt_mono
  intro x hx
  by_cases h1 : eligible x=true
  · simp [h1,h x hx h1]
  · cases hh : eligible x <;> simp_all

example : sourceGate 31 1 [true,true,true,true,false] = true := by decide
example : sourceGate 341 1 [true,false,true,false,true,false,true,false,false] = false := by decide

/-- Exact right-to-left square-and-multiply implementation matching
the source's accumulator. The mod reduction after each multiplication
has already been proved sound over unbounded naturals. -/
def powAcc (r a m e : Nat) : Nat :=
  if e=0 then r%m else
    powAcc (if e%2=0 then r else (r*a)%m) ((a*a)%m) m (e/2)
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powAcc_sound (r a m e : Nat) :
    powAcc r a m e=(r*a^e)%m := by
  rw [powAcc]
  split
  next h => simp [h]
  next h =>
    rw [powAcc_sound]
    have hm (x k : Nat) : (x%m)^k%m=x^k%m := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ,Nat.pow_succ,
          Nat.mul_mod ((x%m)^k) (x%m) m,Nat.mod_mod,ih,←Nat.mul_mod]
    have he := Nat.div_add_mod e 2
    have hbit := Nat.mod_lt e (by decide : 0<2)
    have hpow : ((a*a)%m)^(e/2)%m=a^(2*(e/2))%m := by
      rw [hm, Nat.pow_mul]
      simp [Nat.pow_succ,Nat.mul_one,Nat.one_mul]
    rw [Nat.mul_mod _ _ m,hpow]
    by_cases z : e%2=0
    · simp only [z,if_true]
      have he' : 2*(e/2)=e := by omega
      rw [he',← Nat.mul_mod]
    · have z1 : e%2=1 := by omega
      rw [if_neg z,Nat.mod_mod,←Nat.mul_mod]
      have he' : (2*(e/2)).succ=e := by omega
      rw [Nat.mul_assoc,Nat.mul_comm a (a^(2*(e/2))),←Nat.pow_succ,he']
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def powMod (a e m : Nat) : Nat := powAcc 1 (a%m) m e

theorem powMod_sound (a e m : Nat) :
    powMod a e m=a^e%m := by
  unfold powMod
  rw [powAcc_sound,Nat.one_mul]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod ((a%m)^e) (a%m) m,
      Nat.mod_mod,ih,←Nat.mul_mod]

theorem powMod_fermat (p : Nat) (hp : Prime p) (h : 2<p) :
    powMod 2 (p-1) p=1 := by rw [powMod_sound,fermat p 2 hp (by decide) h]

/-- Source's fused wheel and direct modular test, with no supplied
bit certificates. This is a checker at the mathematical integer level;
the independent C++ verifier uses the same exact modular operations. -/
def primaryGate (n d : Nat) : Bool :=
  decide (Nat.gcd (n%111546435) 111546435=1) &&
  (if d≤4000000 ∧ n<2^63 then
    trialGate n (trialMore.filter (fun k => decide (k<n))) &&
      decide (powMod 2 (n-1) n=1)
  else true)

theorem primaryGate_accept (n d : Nat) (hp : Prime n) (hn : 23<n) :
    primaryGate n d=true := by
  have hprod : prod wheelBase=111546435 := by decide
  have hcop : Nat.gcd n (prod wheelBase)=1 := by
    apply gcd_product wheelBase n
    intro x hx
    simp [wheelBase] at hx
    rcases hx with h|h|h|h|h|h|h|h <;> exact prime_gcd n x hp (by omega) (by omega)
  rw [hprod,Nat.gcd_comm n 111546435,Nat.gcd_rec 111546435 n] at hcop
  unfold primaryGate
  simp only [hcop,decide_true,Bool.true_and]
  split
  next h =>
    have ht : trialGate n (trialMore.filter (fun k => decide (k<n)))=true := by
      apply trialGate_prime n _ hp
      intro k hk
      have hh := List.mem_filter.mp hk
      have hlt : k<n := of_decide_eq_true hh.2
      have hmem := hh.1
      simp [trialMore] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    rw [ht,powMod_fermat n hp (by omega)]
    rfl
  next => rfl

/-- Overflow bound for 128-bit exact multiply of reduced residues.
The source only runs Fermat when the modulus is below 2^63. -/
theorem wide_multiply_fits (x y p : Nat)
    (hx : x<p) (hy : y<p) (hp : p<2^63) :
    x*y<2^128 := by
  have hh : x*y≤(2^63)*(2^63) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Replacing an unresolved rough shift by its wheel residue is exact
for every divisor of the wheel. -/
theorem wheel_congruence (d v r W k : Nat) (hk : k∣W)
    (hr : v%W=r%W) : (2*d*v+1)%k=(2*d*r+1)%k := by
  have hm : v%k=r%k := by
    rw [←Nat.mod_mod_of_dvd v hk,hr,Nat.mod_mod_of_dvd r hk]
  rw [Nat.add_mod (2*d*v) 1 k,Nat.add_mod (2*d*r) 1 k,
    Nat.mul_mod (2*d) v k,Nat.mul_mod (2*d) r k,hm]

/-- Every unit multiplier modulo p has a unique nonzero residue
producing p-1. Thus there is an omitted bin when an extra-prime wheel
rejection is applied to an unresolved shift known to be a unit. -/
theorem forbidden_bin (p a : Nat) (hp : Prime p) (ha : 0<a) (hal : a<p) :
    ∃ b : Nat,0<b ∧ b<p ∧ (a*b)%p=p-1 := by
  let xs := List.range' 1 (p-1)
  let f := fun x : Nat => (x*a)%p
  have hpp : 0<p := by have := hp.1; omega
  have hs (x : Nat) : x∈xs ↔ 0<x ∧ x<p := by
    dsimp [xs]
    rw [List.mem_range'_1]
    have := hp.1
    omega
  have gca := prime_gcd p a hp ha hal
  have hmapx (x : Nat) (hx : x∈xs) : f x∈xs := by
    rw [hs]
    have hx0 := (hs x).1 hx
    have hh : ¬p∣x*a := by
      intro hd
      have hxdiv := dvd_cancel p x a gca hd
      have hl := Nat.le_of_dvd hx0.1 hxdiv
      omega
    exact ⟨Nat.emod_pos_of_not_dvd hh,Nat.mod_lt _ hpp⟩
  have hnd : xs.Nodup := List.nodup_range'
  have hndm : (xs.map f).Nodup := nodup_map_inj xs f hnd (by
    intro x hx y hy h
    exact mod_mul_cancel_small p x y a ((hs x).1 hx).2 ((hs y).1 hy).2 gca h)
  have hperm : (xs.map f).Perm xs :=
    perm_of_nodup_subset_len _ _ hndm hnd (by
      intro y hy
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hy
      rw [←he]
      exact hmapx x hx) (by simp)
  have hh : p-1∈xs := (hs _).2 (by have := hp.1; omega)
  obtain ⟨b,hb,hf⟩ := List.mem_map.mp (hperm.mem_iff.mpr hh)
  exact ⟨b,(hs b).1 hb |>.1,(hs b).1 hb |>.2,by simpa [f,Nat.mul_comm] using hf⟩

/-- If the gate can reject a bucket of at least minCount base-admitted
divisors, subtracting minCount is sound. Different extra primes may
be compared by maximum rejection, but must not have their minima summed. -/
theorem subtract_bucket_bound {α : Type} (xs : List α)
    (base eligible bucket : α→Bool) (minCount : Nat)
    (hIn : ∀ x∈xs,eligible x=true → base x=true)
    (hOut : ∀ x∈xs,eligible x=true → bucket x=false)
    (hBucket : ∀ x∈xs,bucket x=true → base x=true)
    (hmin : minCount≤mass xs (fun _ => 1) bucket) :
    mass xs (fun _ => 1) eligible ≤ mass xs (fun _ => 1) base-minCount := by
  have hs : mass xs (fun _ => 1) eligible+mass xs (fun _ => 1) bucket≤
      mass xs (fun _ => 1) base := by
    unfold mass
    rw [←wt_add]
    apply wt_mono
    intro x hx
    cases he : eligible x
    · cases hb : bucket x
      · simp [he,hb]
      · simp [he,hb,hBucket x hx hb]
    · simp [he,hIn x hx he,hOut x hx he]
  omega

theorem max_rejection_safe (E B L R : Nat)
    (hL : E≤B-L) (hR : E≤B-R) : E≤B-max L R := by
  by_cases h : L≤R
  · simpa [Nat.max_eq_right h] using hR
  · simpa [Nat.max_eq_left (by omega : R≤L)] using hL

example : powMod 2 30 31 = 1 := by rw [powMod_sound]
set_option exponentiation.threshold 512 in
example : powMod 2 340 341 = 1 := by rw [powMod_sound] -- pseudoprime still accepted by Fermat alone

#print axioms powAcc_sound
#print axioms powMod_fermat
#print axioms forbidden_bin
#print axioms subtract_bucket_bound
#print axioms fermat
#print axioms modBits_sound
#print axioms sourceGate_accept
#print axioms gate_count_upper
end EP273.PrefixGate

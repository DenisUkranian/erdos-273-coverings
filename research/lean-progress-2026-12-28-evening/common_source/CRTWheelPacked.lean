import PackedLanes
import CRT273

/-! Concrete verified reindexing of the 5760 unit residues modulo
15015 by CRT generator exponents. Each multiplication by one of the
five lifted generators is a cyclic shift of one independent lane
coordinate. All finite roster checks use kernel decide, hence no
unverified native arithmetic. -/
namespace EP273.CRTWheelPacked
open EP273.PackedLanes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2000000

def W : Nat := 15015
def lanes : Nat := 5760

def unitAt (i : Nat) : Nat :=
  (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*
   6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*
   6931^(axisDigit i 480 12))%W

def log3 (r : Nat) : Nat := match r%3 with | 1=>0 | 2=>1 | _=>0
def log5 (r : Nat) : Nat := match r%5 with | 1=>0 | 2=>1 | 4=>2 | 3=>3 | _=>0
def log7 (r : Nat) : Nat := match r%7 with | 1=>0 | 3=>1 | 2=>2 | 6=>3 | 4=>4 | 5=>5 | _=>0
def log11 (r : Nat) : Nat := match r%11 with
  | 1=>0 | 2=>1 | 4=>2 | 8=>3 | 5=>4 | 10=>5 | 9=>6 | 7=>7 | 3=>8 | 6=>9 | _=>0
def log13 (r : Nat) : Nat := match r%13 with
  | 1=>0 | 2=>1 | 4=>2 | 8=>3 | 3=>4 | 6=>5 | 12=>6 | 11=>7 | 9=>8 | 5=>9 | 10=>10 | 7=>11 | _=>0

def indexOf (r : Nat) : Nat :=
  log3 r+2*log5 r+8*log7 r+48*log11 r+480*log13 r


theorem modPowCongr (a b m e : Nat) (h : a%m=b%m) : a^e%m=b^e%m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod (a^e) a m,Nat.mul_mod (b^e) b m,ih,h]

theorem modMulCongr (a b c d m : Nat) (h1 : a%m=c%m) (h2 : b%m=d%m) :
    (a*b)%m=(c*d)%m := by
  rw [Nat.mul_mod a b m,Nat.mul_mod c d m,h1,h2]

theorem modProd5 (a b c d e A B C D E m : Nat)
    (h1 : a%m=A%m) (h2 : b%m=B%m) (h3 : c%m=C%m)
    (h4 : d%m=D%m) (h5 : e%m=E%m) :
    (a*b*c*d*e)%m=(A*B*C*D*E)%m :=
  modMulCongr _ _ _ _ m (modMulCongr _ _ _ _ m
    (modMulCongr _ _ _ _ m (modMulCongr _ _ _ _ m h1 h2) h3) h4) h5

theorem unitAt_mod3 (i : Nat) : unitAt i%3=2^(axisDigit i 1 2)%3 := by
  unfold unitAt W
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15015)]
  have H := modProd5 (5006^(axisDigit i 1 2)) (6007^(axisDigit i 2 4)) (6436^(axisDigit i 8 6)) (1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) (2^(axisDigit i 1 2)) (1^(axisDigit i 2 4)) (1^(axisDigit i 8 6)) (1^(axisDigit i 48 10)) (1^(axisDigit i 480 12)) 3
    (modPowCongr 5006 2 3 (axisDigit i 1 2) (by decide))
    (modPowCongr 6007 1 3 (axisDigit i 2 4) (by decide))
    (modPowCongr 6436 1 3 (axisDigit i 8 6) (by decide))
    (modPowCongr 1366 1 3 (axisDigit i 48 10) (by decide))
    (modPowCongr 6931 1 3 (axisDigit i 480 12) (by decide))
  simpa using H

theorem log3_lt (r : Nat) : log3 r<2 := by
  have ht := Nat.mod_lt r (by decide : 0<3)
  have he : r%3=0∨r%3=1∨r%3=2 := by omega
  rcases he with h|h|h <;> simp [log3,h]

theorem log3_pow (e : Nat) (he : e<2) : log3 (2^e)=e := by
  have h : e=0∨e=1 := by omega
  rcases h with h|h <;> subst e <;> decide

theorem pow_log3 (r : Nat) (hr : r%3≠0) : 2^(log3 r)%3=r%3 := by
  have ht := Nat.mod_lt r (by decide : 0<3)
  have he : r%3=1∨r%3=2 := by omega
  rcases he with h|h <;> simp [log3,h]

theorem unitAt_mod5 (i : Nat) : unitAt i%5=2^(axisDigit i 2 4)%5 := by
  unfold unitAt W
  rw [Nat.mod_mod_of_dvd _ (by decide : 5∣15015)]
  have H := modProd5 (5006^(axisDigit i 1 2)) (6007^(axisDigit i 2 4)) (6436^(axisDigit i 8 6)) (1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) (1^(axisDigit i 1 2)) (2^(axisDigit i 2 4)) (1^(axisDigit i 8 6)) (1^(axisDigit i 48 10)) (1^(axisDigit i 480 12)) 5
    (modPowCongr 5006 1 5 (axisDigit i 1 2) (by decide))
    (modPowCongr 6007 2 5 (axisDigit i 2 4) (by decide))
    (modPowCongr 6436 1 5 (axisDigit i 8 6) (by decide))
    (modPowCongr 1366 1 5 (axisDigit i 48 10) (by decide))
    (modPowCongr 6931 1 5 (axisDigit i 480 12) (by decide))
  simpa using H

theorem log5_lt (r : Nat) : log5 r<4 := by
  have ht := Nat.mod_lt r (by decide : 0<5)
  have he : r%5=0∨r%5=1∨r%5=2∨r%5=3∨r%5=4 := by omega
  rcases he with h|h|h|h|h <;> simp [log5,h]

theorem log5_pow (e : Nat) (he : e<4) : log5 (2^e)=e := by
  have h : e=0∨e=1∨e=2∨e=3 := by omega
  rcases h with h|h|h|h <;> subst e <;> decide

theorem pow_log5 (r : Nat) (hr : r%5≠0) : 2^(log5 r)%5=r%5 := by
  have ht := Nat.mod_lt r (by decide : 0<5)
  have he : r%5=1∨r%5=2∨r%5=3∨r%5=4 := by omega
  rcases he with h|h|h|h <;> simp [log5,h]

theorem unitAt_mod7 (i : Nat) : unitAt i%7=3^(axisDigit i 8 6)%7 := by
  unfold unitAt W
  rw [Nat.mod_mod_of_dvd _ (by decide : 7∣15015)]
  have H := modProd5 (5006^(axisDigit i 1 2)) (6007^(axisDigit i 2 4)) (6436^(axisDigit i 8 6)) (1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) (1^(axisDigit i 1 2)) (1^(axisDigit i 2 4)) (3^(axisDigit i 8 6)) (1^(axisDigit i 48 10)) (1^(axisDigit i 480 12)) 7
    (modPowCongr 5006 1 7 (axisDigit i 1 2) (by decide))
    (modPowCongr 6007 1 7 (axisDigit i 2 4) (by decide))
    (modPowCongr 6436 3 7 (axisDigit i 8 6) (by decide))
    (modPowCongr 1366 1 7 (axisDigit i 48 10) (by decide))
    (modPowCongr 6931 1 7 (axisDigit i 480 12) (by decide))
  simpa using H

theorem log7_lt (r : Nat) : log7 r<6 := by
  have ht := Nat.mod_lt r (by decide : 0<7)
  have he : r%7=0∨r%7=1∨r%7=2∨r%7=3∨r%7=4∨r%7=5∨r%7=6 := by omega
  rcases he with h|h|h|h|h|h|h <;> simp [log7,h]

theorem log7_pow (e : Nat) (he : e<6) : log7 (3^e)=e := by
  have h : e=0∨e=1∨e=2∨e=3∨e=4∨e=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst e <;> decide

theorem pow_log7 (r : Nat) (hr : r%7≠0) : 3^(log7 r)%7=r%7 := by
  have ht := Nat.mod_lt r (by decide : 0<7)
  have he : r%7=1∨r%7=2∨r%7=3∨r%7=4∨r%7=5∨r%7=6 := by omega
  rcases he with h|h|h|h|h|h <;> simp [log7,h]

theorem unitAt_mod11 (i : Nat) : unitAt i%11=2^(axisDigit i 48 10)%11 := by
  unfold unitAt W
  rw [Nat.mod_mod_of_dvd _ (by decide : 11∣15015)]
  have H := modProd5 (5006^(axisDigit i 1 2)) (6007^(axisDigit i 2 4)) (6436^(axisDigit i 8 6)) (1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) (1^(axisDigit i 1 2)) (1^(axisDigit i 2 4)) (1^(axisDigit i 8 6)) (2^(axisDigit i 48 10)) (1^(axisDigit i 480 12)) 11
    (modPowCongr 5006 1 11 (axisDigit i 1 2) (by decide))
    (modPowCongr 6007 1 11 (axisDigit i 2 4) (by decide))
    (modPowCongr 6436 1 11 (axisDigit i 8 6) (by decide))
    (modPowCongr 1366 2 11 (axisDigit i 48 10) (by decide))
    (modPowCongr 6931 1 11 (axisDigit i 480 12) (by decide))
  simpa using H

theorem log11_lt (r : Nat) : log11 r<10 := by
  have ht := Nat.mod_lt r (by decide : 0<11)
  have he : r%11=0∨r%11=1∨r%11=2∨r%11=3∨r%11=4∨r%11=5∨r%11=6∨r%11=7∨r%11=8∨r%11=9∨r%11=10 := by omega
  rcases he with h|h|h|h|h|h|h|h|h|h|h <;> simp [log11,h]

theorem log11_pow (e : Nat) (he : e<10) : log11 (2^e)=e := by
  have h : e=0∨e=1∨e=2∨e=3∨e=4∨e=5∨e=6∨e=7∨e=8∨e=9 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide

theorem pow_log11 (r : Nat) (hr : r%11≠0) : 2^(log11 r)%11=r%11 := by
  have ht := Nat.mod_lt r (by decide : 0<11)
  have he : r%11=1∨r%11=2∨r%11=3∨r%11=4∨r%11=5∨r%11=6∨r%11=7∨r%11=8∨r%11=9∨r%11=10 := by omega
  rcases he with h|h|h|h|h|h|h|h|h|h <;> simp [log11,h]

theorem unitAt_mod13 (i : Nat) : unitAt i%13=2^(axisDigit i 480 12)%13 := by
  unfold unitAt W
  rw [Nat.mod_mod_of_dvd _ (by decide : 13∣15015)]
  have H := modProd5 (5006^(axisDigit i 1 2)) (6007^(axisDigit i 2 4)) (6436^(axisDigit i 8 6)) (1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) (1^(axisDigit i 1 2)) (1^(axisDigit i 2 4)) (1^(axisDigit i 8 6)) (1^(axisDigit i 48 10)) (2^(axisDigit i 480 12)) 13
    (modPowCongr 5006 1 13 (axisDigit i 1 2) (by decide))
    (modPowCongr 6007 1 13 (axisDigit i 2 4) (by decide))
    (modPowCongr 6436 1 13 (axisDigit i 8 6) (by decide))
    (modPowCongr 1366 1 13 (axisDigit i 48 10) (by decide))
    (modPowCongr 6931 2 13 (axisDigit i 480 12) (by decide))
  simpa using H

theorem log13_lt (r : Nat) : log13 r<12 := by
  have ht := Nat.mod_lt r (by decide : 0<13)
  have he : r%13=0∨r%13=1∨r%13=2∨r%13=3∨r%13=4∨r%13=5∨r%13=6∨r%13=7∨r%13=8∨r%13=9∨r%13=10∨r%13=11∨r%13=12 := by omega
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [log13,h]

theorem log13_pow (e : Nat) (he : e<12) : log13 (2^e)=e := by
  have h : e=0∨e=1∨e=2∨e=3∨e=4∨e=5∨e=6∨e=7∨e=8∨e=9∨e=10∨e=11 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide

theorem pow_log13 (r : Nat) (hr : r%13≠0) : 2^(log13 r)%13=r%13 := by
  have ht := Nat.mod_lt r (by decide : 0<13)
  have he : r%13=1∨r%13=2∨r%13=3∨r%13=4∨r%13=5∨r%13=6∨r%13=7∨r%13=8∨r%13=9∨r%13=10∨r%13=11∨r%13=12 := by omega
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [log13,h]


theorem idx_digits (r : Nat) :
    axisDigit (indexOf r) 1 2=log3 r ∧
    axisDigit (indexOf r) 2 4=log5 r ∧
    axisDigit (indexOf r) 8 6=log7 r ∧
    axisDigit (indexOf r) 48 10=log11 r ∧
    axisDigit (indexOf r) 480 12=log13 r := by
  have h0:=log3_lt r
  have h1:=log5_lt r
  have h2:=log7_lt r
  have h3:=log11_lt r
  have h4:=log13_lt r
  unfold axisDigit indexOf
  omega

theorem idx_lt (r : Nat) : indexOf r<lanes := by
  have h0:=log3_lt r
  have h1:=log5_lt r
  have h2:=log7_lt r
  have h3:=log11_lt r
  have h4:=log13_lt r
  unfold indexOf lanes
  omega

theorem index_unitAt (i : Nat) (hi : i<lanes) : indexOf (unitAt i)=i := by
  have h3 : log3 (unitAt i)=axisDigit i 1 2 := by
    have hh := log3_pow (axisDigit i 1 2) (Nat.mod_lt _ (by decide))
    unfold log3 at hh ⊢
    rw [unitAt_mod3]
    exact hh
  have h5 : log5 (unitAt i)=axisDigit i 2 4 := by
    have hh := log5_pow (axisDigit i 2 4) (Nat.mod_lt _ (by decide))
    unfold log5 at hh ⊢
    rw [unitAt_mod5]
    exact hh
  have h7 : log7 (unitAt i)=axisDigit i 8 6 := by
    have hh := log7_pow (axisDigit i 8 6) (Nat.mod_lt _ (by decide))
    unfold log7 at hh ⊢
    rw [unitAt_mod7]
    exact hh
  have h11 : log11 (unitAt i)=axisDigit i 48 10 := by
    have hh := log11_pow (axisDigit i 48 10) (Nat.mod_lt _ (by decide))
    unfold log11 at hh ⊢
    rw [unitAt_mod11]
    exact hh
  have h13 : log13 (unitAt i)=axisDigit i 480 12 := by
    have hh := log13_pow (axisDigit i 480 12) (Nat.mod_lt _ (by decide))
    unfold log13 at hh ⊢
    rw [unitAt_mod13]
    exact hh
  unfold indexOf
  rw [h3,h5,h7,h11,h13]
  unfold axisDigit lanes at *
  omega


theorem unitAt_index (r : Nat) (hr : r<W) (hu : Nat.gcd r W=1) :
    indexOf r<lanes ∧ unitAt (indexOf r)=r := by
  refine ⟨idx_lt r,?_⟩
  have hnon (p : Nat) (hp : 1<p) (hd : p∣W) : r%p≠0 := by
    intro h
    have H := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) hd
    rw [hu] at H
    have h1 := Nat.eq_one_of_dvd_one H
    omega
  have ⟨h0,h1,h2,h3,h4⟩ := idx_digits r
  have hu3 : unitAt (indexOf r)%3=r%3 := by rw [unitAt_mod3,h0,pow_log3 r (hnon 3 (by decide) (by decide))]
  have hu5 : unitAt (indexOf r)%5=r%5 := by rw [unitAt_mod5,h1,pow_log5 r (hnon 5 (by decide) (by decide))]
  have hu7 : unitAt (indexOf r)%7=r%7 := by rw [unitAt_mod7,h2,pow_log7 r (hnon 7 (by decide) (by decide))]
  have hu11 : unitAt (indexOf r)%11=r%11 := by rw [unitAt_mod11,h3,pow_log11 r (hnon 11 (by decide) (by decide))]
  have hu13 : unitAt (indexOf r)%13=r%13 := by rw [unitAt_mod13,h4,pow_log13 r (hnon 13 (by decide) (by decide))]

  have HC : EP273.Reduction.CoordinateOK [3,5,7,11,13] := by
    simp only [EP273.Reduction.CoordinateOK,EP273.Reduction.prodNat]
    decide
  apply EP273.Reduction.crt_list_unique [3,5,7,11,13] HC
  · exact Nat.mod_lt _ (by decide)
  · exact hr
  · simp [EP273.Reduction.coordMap,hu3,hu5,hu7,hu11,hu13]

structure Axis where
  stride : Nat
  len : Nat
  g : Nat
deriving Repr, DecidableEq
def axis0 : Axis := ⟨1,2,5006⟩
def axis1 : Axis := ⟨2,4,6007⟩
def axis2 : Axis := ⟨8,6,6436⟩
def axis3 : Axis := ⟨48,10,1366⟩
def axis4 : Axis := ⟨480,12,6931⟩

def axisCertificate (a : Axis) : Prop :=
  ∀ i<lanes,axisSource i a.stride a.len 1<lanes ∧
    (unitAt (axisSource i a.stride a.len 1)*a.g)%W=unitAt i

theorem pow_wrap (g u v k : Nat) (hg : g^k%W=1)
    (h : u+1=v∨u+1=v+k) : (g^u*g)%W=g^v%W := by
  rw [←Nat.pow_succ]
  change g^(u+1)%W=g^v%W
  rcases h with h|h
  · rw [h]
  · rw [h,Nat.pow_add,Nat.mul_mod _ _ W,hg,Nat.mul_one,Nat.mod_mod]

theorem axis0_digits (i : Nat) (hi : i<lanes) :
    axisSource i 1 2 1<lanes ∧
    (axisDigit (axisSource i 1 2 1) 1 2+1=axisDigit i 1 2 ∨ axisDigit (axisSource i 1 2 1) 1 2+1=axisDigit i 1 2+2) ∧
    axisDigit (axisSource i 1 2 1) 2 4=axisDigit i 2 4 ∧
    axisDigit (axisSource i 1 2 1) 8 6=axisDigit i 8 6 ∧
    axisDigit (axisSource i 1 2 1) 48 10=axisDigit i 48 10 ∧
    axisDigit (axisSource i 1 2 1) 480 12=axisDigit i 480 12 := by
  unfold axisSource axisDigit lanes at *
  split <;> omega

theorem axis0_certificate : axisCertificate axis0 := by
  intro i hi
  have ⟨h0,d0,d1,d2,d3,d4⟩ := axis0_digits i hi
  refine ⟨h0,?_⟩
  unfold axis0 at *
  unfold unitAt
  rw [Nat.mul_mod _ _ W,Nat.mod_mod,←Nat.mul_mod]
  rw [d1]
  rw [d2]
  rw [d3]
  rw [d4]
  have H := modMulCongr (6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (5006^(axisDigit (axisSource i 1 2 1) 1 2)*5006) (6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (5006^(axisDigit i 1 2)) W rfl (pow_wrap 5006 _ _ 2 (by decide) d0)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

theorem axis1_digits (i : Nat) (hi : i<lanes) :
    axisSource i 2 4 1<lanes ∧
    axisDigit (axisSource i 2 4 1) 1 2=axisDigit i 1 2 ∧
    (axisDigit (axisSource i 2 4 1) 2 4+1=axisDigit i 2 4 ∨ axisDigit (axisSource i 2 4 1) 2 4+1=axisDigit i 2 4+4) ∧
    axisDigit (axisSource i 2 4 1) 8 6=axisDigit i 8 6 ∧
    axisDigit (axisSource i 2 4 1) 48 10=axisDigit i 48 10 ∧
    axisDigit (axisSource i 2 4 1) 480 12=axisDigit i 480 12 := by
  unfold axisSource axisDigit lanes at *
  split <;> omega

theorem axis1_certificate : axisCertificate axis1 := by
  intro i hi
  have ⟨h0,d0,d1,d2,d3,d4⟩ := axis1_digits i hi
  refine ⟨h0,?_⟩
  unfold axis1 at *
  unfold unitAt
  rw [Nat.mul_mod _ _ W,Nat.mod_mod,←Nat.mul_mod]
  rw [d0]
  rw [d2]
  rw [d3]
  rw [d4]
  have H := modMulCongr (5006^(axisDigit i 1 2)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (6007^(axisDigit (axisSource i 2 4 1) 2 4)*6007) (5006^(axisDigit i 1 2)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (6007^(axisDigit i 2 4)) W rfl (pow_wrap 6007 _ _ 4 (by decide) d1)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

theorem axis2_digits (i : Nat) (hi : i<lanes) :
    axisSource i 8 6 1<lanes ∧
    axisDigit (axisSource i 8 6 1) 1 2=axisDigit i 1 2 ∧
    axisDigit (axisSource i 8 6 1) 2 4=axisDigit i 2 4 ∧
    (axisDigit (axisSource i 8 6 1) 8 6+1=axisDigit i 8 6 ∨ axisDigit (axisSource i 8 6 1) 8 6+1=axisDigit i 8 6+6) ∧
    axisDigit (axisSource i 8 6 1) 48 10=axisDigit i 48 10 ∧
    axisDigit (axisSource i 8 6 1) 480 12=axisDigit i 480 12 := by
  unfold axisSource axisDigit lanes at *
  split <;> omega

theorem axis2_certificate : axisCertificate axis2 := by
  intro i hi
  have ⟨h0,d0,d1,d2,d3,d4⟩ := axis2_digits i hi
  refine ⟨h0,?_⟩
  unfold axis2 at *
  unfold unitAt
  rw [Nat.mul_mod _ _ W,Nat.mod_mod,←Nat.mul_mod]
  rw [d0]
  rw [d1]
  rw [d3]
  rw [d4]
  have H := modMulCongr (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (6436^(axisDigit (axisSource i 8 6 1) 8 6)*6436) (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*1366^(axisDigit i 48 10)*6931^(axisDigit i 480 12)) (6436^(axisDigit i 8 6)) W rfl (pow_wrap 6436 _ _ 6 (by decide) d2)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

theorem axis3_digits (i : Nat) (hi : i<lanes) :
    axisSource i 48 10 1<lanes ∧
    axisDigit (axisSource i 48 10 1) 1 2=axisDigit i 1 2 ∧
    axisDigit (axisSource i 48 10 1) 2 4=axisDigit i 2 4 ∧
    axisDigit (axisSource i 48 10 1) 8 6=axisDigit i 8 6 ∧
    (axisDigit (axisSource i 48 10 1) 48 10+1=axisDigit i 48 10 ∨ axisDigit (axisSource i 48 10 1) 48 10+1=axisDigit i 48 10+10) ∧
    axisDigit (axisSource i 48 10 1) 480 12=axisDigit i 480 12 := by
  unfold axisSource axisDigit lanes at *
  split <;> omega

theorem axis3_certificate : axisCertificate axis3 := by
  intro i hi
  have ⟨h0,d0,d1,d2,d3,d4⟩ := axis3_digits i hi
  refine ⟨h0,?_⟩
  unfold axis3 at *
  unfold unitAt
  rw [Nat.mul_mod _ _ W,Nat.mod_mod,←Nat.mul_mod]
  rw [d0]
  rw [d1]
  rw [d2]
  rw [d4]
  have H := modMulCongr (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*6931^(axisDigit i 480 12)) (1366^(axisDigit (axisSource i 48 10 1) 48 10)*1366) (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*6931^(axisDigit i 480 12)) (1366^(axisDigit i 48 10)) W rfl (pow_wrap 1366 _ _ 10 (by decide) d3)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

theorem axis4_digits (i : Nat) (hi : i<lanes) :
    axisSource i 480 12 1<lanes ∧
    axisDigit (axisSource i 480 12 1) 1 2=axisDigit i 1 2 ∧
    axisDigit (axisSource i 480 12 1) 2 4=axisDigit i 2 4 ∧
    axisDigit (axisSource i 480 12 1) 8 6=axisDigit i 8 6 ∧
    axisDigit (axisSource i 480 12 1) 48 10=axisDigit i 48 10 ∧
    (axisDigit (axisSource i 480 12 1) 480 12+1=axisDigit i 480 12 ∨ axisDigit (axisSource i 480 12 1) 480 12+1=axisDigit i 480 12+12) := by
  unfold axisSource axisDigit lanes at *
  split <;> omega

theorem axis4_certificate : axisCertificate axis4 := by
  intro i hi
  have ⟨h0,d0,d1,d2,d3,d4⟩ := axis4_digits i hi
  refine ⟨h0,?_⟩
  unfold axis4 at *
  unfold unitAt
  rw [Nat.mul_mod _ _ W,Nat.mod_mod,←Nat.mul_mod]
  rw [d0]
  rw [d1]
  rw [d2]
  rw [d3]
  have H := modMulCongr (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)) (6931^(axisDigit (axisSource i 480 12 1) 480 12)*6931) (5006^(axisDigit i 1 2)*6007^(axisDigit i 2 4)*6436^(axisDigit i 8 6)*1366^(axisDigit i 48 10)) (6931^(axisDigit i 480 12)) W rfl (pow_wrap 6931 _ _ 12 (by decide) d4)
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

theorem packedUnitTransport (P b i j : Nat) (a : Axis)
    (hs : 0<a.stride) (hi : i<lanes) (hj : j<b)
    (ha : axisCertificate a) :
    let r := axisSource i a.stride a.len 1
    r<lanes ∧ (unitAt r*a.g)%W=unitAt i ∧
    (axisRotate P b lanes a.stride a.len 1).testBit (b*i+j)=
      P.testBit (b*r+j) := by
  exact ⟨(ha i hi).1,(ha i hi).2,axisRotate_bit P b lanes a.stride a.len 1 i j hs hi hj⟩

theorem unitAt_injective (i j : Nat) (hi : i<lanes) (hj : j<lanes)
    (h : unitAt i=unitAt j) : i=j := by
  have hh := congrArg indexOf h
  rw [index_unitAt i hi,index_unitAt j hj] at hh
  exact hh

structure Spec where
  a : Axis
  blocks : Nat
  count : Nat

def validSpec (z : Spec) : Prop :=
  0<z.a.stride ∧ 0<z.a.len ∧ z.a.stride*z.a.len*z.blocks=lanes ∧ axisCertificate z.a

def rotateRepeat (P b : Nat) (a : Axis) : Nat→Nat
  | 0=>P
  | t+1=>fastAxisRotate (rotateRepeat P b a t) b lanes a.stride a.len

theorem repeat_transport (P b i j : Nat) (a : Axis) (blocks count : Nat)
    (hb : 0<b) (hs : 0<a.stride) (hk : 0<a.len)
    (shape : a.stride*a.len*blocks=lanes) (ha : axisCertificate a)
    (hi : i<lanes) (hj : j<b) :
    ∃ r<lanes,(unitAt r*a.g^count)%W=unitAt i ∧
      (rotateRepeat P b a count).testBit (b*i+j)=P.testBit (b*r+j) := by
  induction count generalizing i with
  | zero =>
    refine ⟨i,hi,?_⟩
    simp [rotateRepeat,unitAt,Nat.mod_mod]
  | succ t ih =>
    have hh := fastAxisRotate_bit (rotateRepeat P b a t) b a.stride a.len blocks i j hb hs hk
      (by rwa [shape]) hj
    rw [shape] at hh
    obtain ⟨r,hr,hm,hbit⟩ := ih (axisSource i a.stride a.len 1) (ha i hi).1
    refine ⟨r,hr,?_,?_⟩
    · rw [Nat.pow_succ,←Nat.mul_assoc]
      have hm' : (unitAt r*a.g^t)%W=unitAt (axisSource i a.stride a.len 1)%W := by simpa [unitAt,Nat.mod_mod] using hm
      rw [modMulCongr _ _ _ _ W hm' rfl]
      exact (ha i hi).2
    · rw [rotateRepeat,hh,hbit]

def specProduct : List Spec→Nat
  | []=>1
  | z::zs=>z.a.g^z.count*specProduct zs

def applySpecs (P b : Nat) : List Spec→Nat
  | []=>P
  | z::zs=>applySpecs (rotateRepeat P b z.a z.count) b zs

theorem applySpecs_transport (P b i j : Nat) (zs : List Spec)
    (hb : 0<b) (hi : i<lanes) (hj : j<b) (hv : ∀ z∈zs,validSpec z) :
    ∃ r<lanes,(unitAt r*specProduct zs)%W=unitAt i ∧
      (applySpecs P b zs).testBit (b*i+j)=P.testBit (b*r+j) := by
  induction zs generalizing P with
  | nil =>
    exact ⟨i,hi,by simp [specProduct,unitAt,Nat.mod_mod],rfl⟩
  | cons z zs ih =>
    have ⟨hs,hk,sh,ha⟩:=hv z (by simp)
    obtain ⟨r,hr,hm,hbit⟩ := ih (rotateRepeat P b z.a z.count)
      (fun x hx=>hv x (by simp [hx]))
    obtain ⟨rr,hrr,hmm,hbits⟩ := repeat_transport P b r j z.a z.blocks z.count
      hb hs hk sh ha hr hj
    refine ⟨rr,hrr,?_,?_⟩
    · unfold specProduct
      rw [←Nat.mul_assoc]
      have hp : (unitAt rr*z.a.g^z.count)%W=unitAt r%W := by simpa [unitAt,Nat.mod_mod] using hmm
      rw [modMulCongr _ _ _ _ W hp rfl,hm]
    · rw [applySpecs,hbit,hbits]

def wheelSpecs (i : Nat) : List Spec :=
  [⟨axis0,2880,axisDigit i 1 2⟩,⟨axis1,720,axisDigit i 2 4⟩,
   ⟨axis2,120,axisDigit i 8 6⟩,⟨axis3,12,axisDigit i 48 10⟩,
   ⟨axis4,1,axisDigit i 480 12⟩]

theorem wheelSpecs_valid (i : Nat) (z : Spec) (hz : z∈wheelSpecs i) :
    validSpec z := by
  simp only [wheelSpecs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h <;> subst z
  · exact ⟨(show 0<1 from by decide),(show 0<2 from by decide),(show 1*2*2880=5760 from by decide),axis0_certificate⟩
  · exact ⟨(show 0<2 from by decide),(show 0<4 from by decide),(show 2*4*720=5760 from by decide),axis1_certificate⟩
  · exact ⟨(show 0<8 from by decide),(show 0<6 from by decide),(show 8*6*120=5760 from by decide),axis2_certificate⟩
  · exact ⟨(show 0<48 from by decide),(show 0<10 from by decide),(show 48*10*12=5760 from by decide),axis3_certificate⟩
  · exact ⟨(show 0<480 from by decide),(show 0<12 from by decide),(show 480*12*1=5760 from by decide),axis4_certificate⟩

theorem specProduct_mod (i : Nat) : specProduct (wheelSpecs i)%W=unitAt i := by
  simp [specProduct,wheelSpecs,axis0,axis1,axis2,axis3,axis4,unitAt,Nat.mul_assoc]

def wheelMultiply (P b x : Nat) : Nat := applySpecs P b (wheelSpecs (indexOf (x%W)))

/-- Every unit rough shift, not merely the five basis generators,
is transported exactly by the compressed packed rotation. -/
theorem wheelMultiply_bit (P b x i j : Nat)
    (hb : 0<b) (hi : i<lanes) (hj : j<b) (hu : Nat.gcd x W=1) :
    ∃ r<lanes,(unitAt r*x)%W=unitAt i ∧
      (wheelMultiply P b x).testBit (b*i+j)=P.testBit (b*r+j) := by
  have hu' : Nat.gcd (x%W) W=1 := by
    rw [←Nat.gcd_rec W x,Nat.gcd_comm W x,hu]
  have hh := (unitAt_index (x%W) (Nat.mod_lt _ (by decide)) hu').2
  obtain ⟨r,hr,hm,hbits⟩ := applySpecs_transport P b i j
     (wheelSpecs (indexOf (x%W))) hb hi hj (wheelSpecs_valid _)
  refine ⟨r,hr,?_,hbits⟩
  rw [Nat.mul_mod _ _ W,specProduct_mod,hh,←Nat.mul_mod] at hm
  exact hm

#print axioms repeat_transport
#print axioms applySpecs_transport
#print axioms wheelMultiply_bit
#print axioms index_unitAt
#print axioms unitAt_index
#print axioms axis0_certificate
#print axioms axis1_certificate
#print axioms axis2_certificate
#print axioms axis3_certificate
#print axioms axis4_certificate
#print axioms packedUnitTransport
end EP273.CRTWheelPacked

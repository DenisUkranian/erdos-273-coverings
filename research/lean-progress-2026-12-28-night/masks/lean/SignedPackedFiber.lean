import SignedProfileCheck
import PackedProjection273
namespace EP273.SignedPackedFiber
open EP273.RootSmoothReflection EP273.PackedProjection EP273.SignedStateProjection EP273.SignedFiberCheck EP273.SignedProfileCheck
set_option autoImplicit false
set_option maxHeartbeats 0

def basisPacked (packed d r : Nat) : Nat := (packed%(B^d-1))/B^r%B

theorem basisPacked_eq (mask packed d r : Nat) (hp:encode H mask=packed) (hd:0<d) (hdiv:d∣H) (hr:r<d) :
    basisPacked packed d r=basisCount mask d r := by
  have he:H/d*d=H := Nat.div_mul_cancel hdiv
  have hn:H/d≤720 := Nat.le_trans (Nat.div_le_self _ _) (by decide)
  have hf:=fold_exact (H/d) d mask hn hd
  rw [he,hp] at hf
  unfold basisPacked
  rw [hf]
  unfold foldPacked
  rw [pack_digit d (countLane (H/d) d mask) (fun i hi=>by
    have h:=strideSum_le (H/d) d mask i
    unfold countLane B;omega) r hr]
  exact (basisCount_sound mask d r).symm

def projectedFast (P packed : Nat) : Option Cylinder→Nat
  | none=>0
  | some c=>basisPacked packed (H.gcd c.m) (c.r%(H.gcd c.m))*(P/(H.lcm c.m))

def signedFast (P packed : Nat) : List STerm→List (Option Cylinder)→Int
  | t::ts,q::qs=>t.sign*Int.ofNat (projectedFast P packed q)+signedFast P packed ts qs
  | _,_=>0

theorem projectedFast_eq (P mask packed : Nat) (hp:encode H mask=packed) (q:Option Cylinder)
    (h:periodValid P q) : projectedFast P packed q=projectedTerm P mask q := by
  cases q with
  | none=>rfl
  | some c=>
    change valid c ∧ H.lcm c.m∣P at h
    simp only [projectedFast,projectedTerm]
    have hg:0<H.gcd c.m:=Nat.gcd_pos_of_pos_right H h.1.1
    rw [basisPacked_eq mask packed _ _ hp hg (Nat.gcd_dvd_left H c.m) (Nat.mod_lt _ hg)]

theorem signedFast_eq (P mask packed : Nat) (hp:encode H mask=packed) (a:Cylinder) (ts:List STerm) (qs:List (Option Cylinder))
    (h:fiberOK P a ts qs=true) : signedFast P packed ts qs=signedValue P mask ts qs := by
  induction ts generalizing qs with
  | nil=>cases qs <;> rfl
  | cons t ts ih=>
    cases qs with
    | nil=>rfl
    | cons q qs=>
      simp only [fiberOK,Bool.and_eq_true,decide_eq_true_eq] at h
      have hq:periodValid P q := by
        cases q with
        | none=>trivial
        | some c=>
          change valid c ∧ H.lcm c.m∣P
          exact of_decide_eq_true h.1.2
      simp only [signedFast,signedValue]
      rw [projectedFast_eq P mask packed hp q hq,ih qs h.2]

def rowFastOK (P packed d r : Nat) (ts : List STerm) (w : FiberRow) : Bool :=
  fiberOK P ⟨d,r⟩ ts w.meets && decide (signedFast P packed ts w.meets=Int.ofNat w.value)

def checkFastFrom (P packed d : Nat) (ts : List STerm) (top second rep : Nat) : Nat→List FiberRow→Bool
  | _,[]=>true
  | r,w::ws=>rowFastOK P packed d r ts w && decide (w.value≤top ∧ (r≠rep→w.value≤second)) &&
      checkFastFrom P packed d ts top second rep (r+1) ws

def profileFastOK (P packed : Nat) (ts : List STerm) (w : Profile) : Bool :=
  decide (0<w.d ∧ w.rows.length=w.d ∧ w.rep<w.d ∧ w.second≤w.top) &&
  checkFastFrom P packed w.d ts w.top w.second w.rep 0 w.rows

theorem rowFast_eq (P mask packed d r : Nat) (hp:encode H mask=packed) (ts:List STerm) (w:FiberRow) :
    rowFastOK P packed d r ts w=rowOK P mask d r ts w := by
  unfold rowFastOK rowOK
  cases h:fiberOK P ⟨d,r⟩ ts w.meets
  · simp
  · rw [signedFast_eq P mask packed hp ⟨d,r⟩ ts w.meets h]

theorem checkFast_eq (P mask packed d : Nat) (hp:encode H mask=packed) (ts:List STerm) (top second rep i : Nat) (ws:List FiberRow) :
    checkFastFrom P packed d ts top second rep i ws=checkFrom P mask d ts top second rep i ws := by
  induction ws generalizing i with
  | nil=>rfl
  | cons w ws ih=>simp only [checkFastFrom,checkFrom,rowFast_eq P mask packed d i hp ts w,ih]

theorem profileFast_sound (P mask packed : Nat) (hp:encode H mask=packed) (ts:List STerm) (w:Profile)
    (h:profileFastOK P packed ts w=true) : profileOK P mask ts w=true := by
  unfold profileFastOK at h
  rw [checkFast_eq P mask packed w.d hp ts w.top w.second w.rep 0 w.rows] at h
  exact h

theorem checkFast_append (P packed d : Nat) (ts:List STerm) (top second rep i:Nat) (xs ys:List FiberRow) :
    checkFastFrom P packed d ts top second rep i (xs++ys)=
      (checkFastFrom P packed d ts top second rep i xs && checkFastFrom P packed d ts top second rep (i+xs.length) ys) := by
  induction xs generalizing i with
  | nil=>simp [checkFastFrom]
  | cons x xs ih=>
    simp only [List.cons_append,checkFastFrom,ih,List.length_cons]
    have e:i+1+xs.length=i+(xs.length+1):=by omega
    rw [e]
    simp [Bool.and_assoc]
end EP273.SignedPackedFiber
#print axioms EP273.SignedPackedFiber.basisPacked_eq
#print axioms EP273.SignedPackedFiber.profileFast_sound
#print axioms EP273.SignedPackedFiber.checkFast_append

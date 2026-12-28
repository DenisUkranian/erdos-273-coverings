import RootPureInventoryData
import RootInventoryBinding
import PeriodicGroupUnion
namespace EP273.DeepInventory
open EP273.RootSmoothReflection EP273.RootPureInventory EP273.RootPureInventoryData EP273.RootGroupUnion EP273.RootInventoryBinding EP273.PeriodicGroupUnion
set_option autoImplicit false
set_option maxHeartbeats 0
structure Spec where
  Q : Nat
  branch : List Nat
  periods : List Nat
  deriving DecidableEq

def period (s : Spec) (i : Nat) : Nat := s.periods[i]?.getD 0

def specOK (s : Spec) : Bool :=
  decide (s.periods.length=s.branch.length+1 ∧ period s 0=720 ∧ s.branch.Nodup ∧
    ∀ i<s.periods.length, 0<period s i ∧ period s i∣s.Q) &&
  (List.range s.branch.length).all (fun i=>decide (period s (i+1)=(period s i).lcm (s.branch[i]?.getD 0)))
-- Freeze depth 0 means root-frozen, depth+1 means never frozen.
structure Info where
  m : Nat
  d : Nat
  freezeDepth : Nat
  d0 : Nat
  d7 : Nat
  w : Nat
  w0 : Nat
  w7 : Nat
  deriving DecidableEq

def ceil (m d : Nat) : Nat := (T*d+m-1)/m

def geom (s : Spec) (a : Info) (d i : Nat) : Bool :=
  decide (0<d ∧ d∣a.m ∧ d∣s.Q ∧ a.m.gcd (d.lcm (period s i))=d)

def infoOK (s : Spec) (a : Info) : Bool :=
  decide (0<a.m ∧ a.freezeDepth≤s.branch.length+1) &&
  if a.freezeDepth=0 then
    geom s a a.d0 0 && geom s a a.d7 4 && decide (a.w0=ceil a.m a.d0 ∧ a.w7=ceil a.m a.d7)
  else
    decide (a.w=ceil a.m a.d) &&
      (List.range (min a.freezeDepth s.branch.length+1)).all (fun i=>geom s a a.d i)

def active (s : Spec) (a : Info) (i : Nat) : Bool :=
  decide (i<a.freezeDepth ∧ a.m∉s.branch.take i)

def activeWeight (s : Spec) (rs : List Info) (i : Nat) : Nat :=
  ((rs.filter (fun a=>active s a i)).map Info.w).sum

def freezeWeight (rs : List Info) (i : Nat) : Nat :=
  ((rs.filter (fun a=>decide (a.freezeDepth=i))).map Info.w).sum

structure Bucket where
  d : Nat
  rs : List Info
  fees : List (Nat×Nat) -- active, newly frozen per depth

def feeRowsOK (s : Spec) (rs : List Info) : Nat→List (Nat×Nat)→Bool
  | _,[]=>true
  | i,p::ps=>decide (p.1=activeWeight s rs i ∧ p.2=freezeWeight rs i) && feeRowsOK s rs (i+1) ps

def bucketOK (s : Spec) (b : Bucket) : Bool :=
  decide (b.fees.length=s.branch.length+1) &&
  b.rs.all (fun a=>infoOK s a && decide (a.d=b.d ∧ 0<a.freezeDepth)) &&
  feeRowsOK s b.rs 0 b.fees

def rootFrozenWeight (rs : List Info) (d : Nat) : Nat := ((rs.filter (fun a=>decide (a.d0=d))).map Info.w0).sum

def laterFrozenWeight (rs : List Info) (d : Nat) : Nat := ((rs.filter (fun a=>decide (a.d7=d))).map Info.w7).sum

def rootFrozenOK (s : Spec) (rs : List Info) (ws0 ws7 : List (Nat×Nat)) : Bool :=
  rs.all (fun a=>infoOK s a && decide (a.freezeDepth=0)) &&
  ws0.all (fun p=>decide (p.2=rootFrozenWeight rs p.1)) &&
  ws7.all (fun p=>decide (p.2=laterFrozenWeight rs p.1)) &&
  rs.all (fun a=>ws0.any (fun p=>decide (p.1=a.d0)) && ws7.any (fun p=>decide (p.1=a.d7)))

def allInfos (bs : List Bucket) (fr : List Info) : List Info := bs.flatMap Bucket.rs++fr

theorem geom_sound (s : Spec) (a : Info) (d i : Nat) (h : geom s a d i=true) :
    0<d ∧ d∣a.m ∧ d∣s.Q ∧ a.m.gcd (d.lcm (period s i))=d := of_decide_eq_true h

theorem active_geometry (s : Spec) (a : Info) (i : Nat) (ha:infoOK s a=true)
    (hi:i≤s.branch.length) (hf:i≤a.freezeDepth) (ha0:0<a.freezeDepth) :
    geom s a a.d i=true ∧ T*a.d≤a.w*a.m := by
  simp only [infoOK,Bool.and_eq_true,decide_eq_true_eq,if_neg (show a.freezeDepth≠0 by omega)] at ha
  have hi':i<min a.freezeDepth s.branch.length+1 := by omega
  have hh:=List.all_eq_true.mp ha.2.2 i (List.mem_range.mpr hi')
  refine ⟨hh,?_⟩
  rw [ha.2.1]
  exact ceil_weight _ _ ha.1.1

theorem frozen_geometry (s : Spec) (a : Info) (ha:infoOK s a=true) (hf:a.freezeDepth=0) :
    geom s a a.d0 0=true ∧ geom s a a.d7 4=true ∧ T*a.d0≤a.w0*a.m ∧ T*a.d7≤a.w7*a.m := by
  simp only [infoOK,Bool.and_eq_true,decide_eq_true_eq,hf,if_true] at ha
  refine ⟨ha.2.1.1,ha.2.1.2,?_,?_⟩
  · rw [ha.2.2.1];exact ceil_weight _ _ ha.1.1
  · rw [ha.2.2.2];exact ceil_weight _ _ ha.1.1

theorem feeRows_at (s : Spec) (rs : List Info) (i : Nat) (ps : List (Nat×Nat))
    (h:feeRowsOK s rs i ps=true) (j:Nat) (hj:j<ps.length) :
    ps[j].1=activeWeight s rs (i+j) ∧ ps[j].2=freezeWeight rs (i+j) := by
  induction ps generalizing i j with
  | nil=>simp at hj
  | cons p ps ih=>
    simp only [feeRowsOK,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero=>simpa using h.1
    | succ j=>
      have e:i+(j+1)=i+1+j:=by omega
      rw [e]
      exact ih (i+1) h.2 j (by simpa using hj)

theorem bucket_fee_at (s : Spec) (b : Bucket) (h:bucketOK s b=true) (i:Nat) (hi:i≤s.branch.length) :
    ∃ hj:i<b.fees.length, b.fees[i].1=activeWeight s b.rs i ∧ b.fees[i].2=freezeWeight b.rs i := by
  simp only [bucketOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hj:i<b.fees.length:=by omega
  exact ⟨hj,by simpa using feeRows_at s b.rs 0 b.fees h.2 i hj⟩
end EP273.DeepInventory
#print axioms EP273.DeepInventory.active_geometry
#print axioms EP273.DeepInventory.frozen_geometry
#print axioms EP273.DeepInventory.bucket_fee_at

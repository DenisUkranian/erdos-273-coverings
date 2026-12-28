import External42CommonAssembly
import CommonSourceRegroupCore273

/-! Literal common.cpp specialization of the standalone regrouping algebra. -/
namespace EP273.CommonSourceGrouping
open EP273.ConditionalHinge EP273.PrefixCore EP273.PrefixRecurrence
open EP273.PrefixStepReplay EP273.External42Steps EP273.PrefixAssembly
open EP273.CRTWheelPacked EP273.External42Buckets EP273.External42CommonAssembly
open EP273.External42BucketReindex EP273.External42PackedBridge
open EP273.External42BucketSource EP273.PackedStageSound EP273.External42MassInvariant
set_option autoImplicit false
set_option maxHeartbeats 200000
abbrev Row := EP273.SourceRegroupCore.Row
abbrev total := @EP273.SourceRegroupCore.total

theorem total_eq_wt {α : Type} (xs : List α) (f : α→Nat) : total xs f=wt xs f := by
  induction xs with | nil=>rfl | cons x xs ih=>simp [total,wt,EP273.SourceRegroupCore.total,ih]

theorem total_map {α β : Type} (xs : List α) (f : α→β) (g : β→Nat) :
    total (xs.map f) g=total xs (fun x=>g (f x)) := by
  induction xs with | nil=>rfl | cons x xs ih=>simp [total,EP273.SourceRegroupCore.total,ih]

def unitRoster : List Nat := (List.range lanes).map unitAt

theorem map_nodup_finite {α β : Type} (xs : List α) (f : α→β)
    (hn : xs.Nodup) (hi : ∀ x∈xs,∀ y∈xs,f x=f y→x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h:=List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 (fun z hz y hy he=>hi z (by simp [hz]) y (by simp [hy]) he)⟩
    intro hm
    obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    exact h.1 (hi y (by simp [hy]) x (by simp) he ▸ hy)

theorem unitRoster_nodup : unitRoster.Nodup := by
  unfold unitRoster
  apply map_nodup_finite _ _ List.nodup_range
  intro i hi j hj he
  exact unitAt_injective i j (List.mem_range.mp hi) (List.mem_range.mp hj) he

theorem mem_unitRoster (r : Nat) (hr : r<W) (hu : Nat.gcd r W=1) : r∈unitRoster := by
  obtain ⟨hi,he⟩:=unitAt_index r hr hu
  exact List.mem_map.mpr ⟨indexOf r,List.mem_range.mpr hi,he⟩

def rowOf (q c : Nat) (big : Bool) (x : PriorKey×Nat) : Row :=
  ⟨decide (isBigKey q big x.1),keyValue x.1*q%W,keyValue x.1*q*q%W,
    threshold q c x.1.N,(firstLine q c x.1.N x.2).sl,(firstLine q c x.1.N x.2).it,
    (secondLine q c x.2).sl,0⟩

theorem row_valid (q c : Nat) (big : Bool) (x : PriorKey×Nat) (hq : 0<q) (hc : 0<c) (hN : 0<x.1.N) :
    (rowOf q c big x).Valid := by
  intro h ht
  exact firstLine_active q c x.1.N x.2 h hq hc hN ht

theorem row_atomA (q c h r : Nat) (big : Bool) (x : PriorKey×Nat) :
    EP273.SourceRegroupCore.atomA (rowOf q c big x) h r=atomA q c h r big x := by
  unfold EP273.SourceRegroupCore.atomA EP273.SourceRegroupCore.firstA EP273.SourceRegroupCore.secondA atomA rowOf
  simp only [decide_eq_true_eq]

theorem row_atomB (q c h r : Nat) (big : Bool) (x : PriorKey×Nat) :
    EP273.SourceRegroupCore.atomB (rowOf q c big x) h r=atomB q c h r big x := by
  unfold EP273.SourceRegroupCore.atomB EP273.SourceRegroupCore.firstB atomB rowOf
  simp only [decide_eq_true_eq]

def coarseTerm (q c : Nat) (big : Bool) (H : Nat→Nat) (x : PriorKey×Nat) : Nat :=
  if isBigKey q big x.1 then
    lineValue (firstLine q c x.1.N x.2) (H (keyValue x.1*q%W))+
    lineValue (secondLine q c x.2) (H (keyValue x.1*q*q%W)) else 0

theorem row_coarseFee (q c : Nat) (big : Bool) (H : Nat→Nat) (x : PriorKey×Nat) :
    EP273.SourceRegroupCore.coarseFee (rowOf q c big x) H=coarseTerm q c big H x := by
  unfold EP273.SourceRegroupCore.coarseFee EP273.SourceRegroupCore.lineFee coarseTerm rowOf
  simp [lineValue,firstLine,secondLine]

theorem keyValue_unit (k : PriorKey) (hk : KeyValid k) : Nat.gcd (keyValue k) W=1 := by
  rcases k with ⟨N,k⟩
  cases k <;> exact hk.2.2.2

theorem row_residues (q c : Nat) (big : Bool) (x : PriorKey×Nat) (hq : Nat.gcd q W=1) (hx : KeyValid x.1) :
    (rowOf q c big x).r1∈unitRoster ∧ (rowOf q c big x).r2∈unitRoster := by
  have hu:=keyValue_unit x.1 hx
  refine ⟨mem_unitRoster _ (Nat.mod_lt _ (by decide)) ?_,mem_unitRoster _ (Nat.mod_lt _ (by decide)) ?_⟩
  · apply mod_unit
    simpa [rowOf,Nat.pow_one] using shifted_unit (keyValue x.1) q 1 hu hq
  · apply mod_unit
    simpa [rowOf,Nat.pow_succ,Nat.mul_assoc] using shifted_unit (keyValue x.1) q 2 hu hq

/-- All exact coarse source residues, including routed big E, have
exactly the same charge as the corresponding key-wise line values. -/
theorem stage_residue_sum (xs : Sparse) (q c : Nat) (big : Bool) (H : Nat→Nat)
    (hq : 0<q) (hc : 0<c) (hqU : Nat.gcd q W=1) (hx : ∀ x∈xs,KeyValid x.1) :
    wt (List.range lanes) (fun i=>
      let R:=unitAt i
      let h:=H R
      h*rawA xs q c h R big-rawB xs q c h R big)=wt xs (coarseTerm q c big H) := by
  let rows:=xs.map (rowOf q c big)
  have hv:∀ a∈rows,a.Valid:=by
    intro a ha
    obtain ⟨x,hx',rfl⟩:=List.mem_map.mp ha
    exact row_valid q c big x hq hc (hx x hx').1
  have hr:∀ a∈rows,a.coarse=true→a.r1∈unitRoster∧a.r2∈unitRoster:=by
    intro a ha _
    obtain ⟨x,hx',rfl⟩:=List.mem_map.mp ha
    exact row_residues q c big x hqU (hx x hx')
  have he:=EP273.SourceRegroupCore.source_coarse_exact rows unitRoster H hv unitRoster_nodup hr
  unfold EP273.SourceRegroupCore.sourceCoarse unitRoster rows at he
  simp only [total_map,total_eq_wt,row_atomA,row_atomB,row_coarseFee] at he
  simp only [wt_map,row_atomA,row_atomB,row_coarseFee] at he
  change _=wt xs (coarseTerm q c big H) at he
  exact he

#print axioms row_valid
#print axioms row_residues
#print axioms stage_residue_sum
end EP273.CommonSourceGrouping

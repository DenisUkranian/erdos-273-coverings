import External42PackedAllStages

/-! Finite block certificate interface for all 162 actual packed
source stages. Only possible divisor counts N are checked. The
omitted counts are proved identically zero by source support; the
certificate never relies on native hashes or arbitrary function
equalities. -/
namespace EP273.PackedFrameCertificate
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageAuto
open EP273.External42MassInvariant
open EP273.External42PackedBridge
open EP273.External42SourceMap
open EP273.External42ReindexD
open EP273.External42PackedAllStages
set_option autoImplicit false

def ns : List Nat := [1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,
  108,128,144,162,192,216,243,256,288,324,384,432,486,512,576,648,729,768,
  864,972,1024,1152,1296,1458,1536,1728,1944,2048]

theorem ns_count : ns.length=48 := by decide
theorem ns_nodup : ns.Nodup := by decide
theorem ns_closed_check : ns.all (fun n=>[0,1,2,3].all (fun e=>
    decide (n*(e+1)≤2048→n*(e+1)∈ns)))=true := by decide

theorem ns_closed (n e : Nat) (hn : n∈ns) (he : e∈[0,1,2,3])
    (hN : n*(e+1)≤2048) : n*(e+1)∈ns :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ns_closed_check n hn) e he) hN

def NSupport (xs : Sparse) : Prop := ∀ x∈xs,x.1.N∈ns

theorem insert_nsupport (xs : Sparse) (dest : PriorKey) (w : Nat)
    (h : NSupport xs) (hd : dest.N∈ns) : NSupport (External42Steps.insert dest w xs) := by
  intro x hx
  have hm : x.1∈(External42Steps.insert dest w xs).map Prod.fst :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  rcases insert_key_mem xs dest x.1 w hm with he|hm
  · rwa [he]
  · obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    rw [←he]
    exact h y hy

theorem sum_nsupport (xs start : Sparse) (h : NSupport xs) (hs : NSupport start) :
    NSupport (sumRows xs start) := by
  induction xs generalizing start with
  | nil=>exact hs
  | cons x xs ih=>
    unfold sumRows
    rw [List.foldl_cons]
    exact ih _ (fun y hy=>h y (by simp [hy])) (insert_nsupport start x.1 x.2 hs (h x (by simp)))

theorem step_nsupport (xs : Sparse) (q c : Nat) (h : NSupport xs) :
    NSupport (extStep xs 15015 240000 q c 1000 (2^52) 2048) := by
  unfold extStep
  apply sum_nsupport
  · intro y hy
    unfold contributions at hy
    obtain ⟨x,hx,he⟩:=List.mem_flatMap.mp hy
    obtain ⟨e,he,hm⟩:=List.mem_flatMap.mp he
    by_cases hn : x.1.N*(e+1)≤2048
    · rw [if_pos hn] at hm
      obtain ⟨j,_,hh⟩:=List.mem_map.mp hm
      rw [←hh]
      exact ns_closed x.1.N e (h x hx) he hn
    · rw [if_neg hn] at hm
      simp at hm
  · simp [NSupport]

theorem weight_outside_ns (xs : Sparse) (k : PriorKey) (h : NSupport xs)
    (hn : k.N∉ns) : weight xs k=0 :=
  EP273.External42BlockReplay.weight_zero xs k (fun x hx he=>hn (he ▸ h x hx))

/-- A finite frame stores one D word and sixteen E words for each
supported N, supplied as an indexed function. All unrepresented N
decode as the zero row by definition. The checker only consults ns. -/
def frame (data : Nat→PackedRow) (N : Nat) : PackedRow :=
  if N∈ns then data N else zeroRow

def rowCheck (a b : PackedRow) : Bool :=
  decide (a.D=b.D) &&(List.range 16).all (fun s=>decide (a.E s=b.E s))

def frameCheck (old new : Nat→PackedRow) (q c : Nat) : Bool :=
  ns.all (fun N=>rowCheck (stageRow old q c N) (new N))

theorem rowCheck_sound (a b : PackedRow) (h : rowCheck a b=true) :
    a.D=b.D ∧ ∀ s<16,a.E s=b.E s := by
  obtain ⟨hd,he⟩:=Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd,fun s hs=>of_decide_eq_true
    (List.all_eq_true.mp he s (List.mem_range.mpr hs))⟩

theorem frameCheck_sound (old new : Nat→PackedRow) (xs : Sparse) (q c : Nat)
    (hRep : PackedRep (frame old) xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hMass : total xs<3*2^52) (hS : NSupport xs)
    (hq : 31≤q) (hu : Nat.gcd q W=1)
    (hA : ∀ e∈[0,1,2,3],lowerAnnulus q c 1000 (2^52) e≤2^52)
    (hCheck : frameCheck (frame old) new q c=true) :
    PackedRep (frame new) (extStep xs 15015 240000 q c 1000 (2^52) 2048) := by
  have h:=packed_step_equiv (frame old) xs q c hRep hU hV
    (sourceOK_of_total _ _ hRep hMass) hq hu hA
  intro N
  by_cases hn : N∈ns
  · unfold frame
    rw [if_pos hn]
    have hh:=rowCheck_sound _ _ (List.all_eq_true.mp hCheck N hn)
    refine ⟨?_,?_,?_,?_⟩
    · rw [←hh.1]
      exact (h N).1
    · intro s hs
      rw [←hh.2 s hs]
      exact (h N).2.1 s hs
    · intro i hi
      rw [←hh.1]
      exact (h N).2.2.1 i hi
    · intro s hs i hi
      rw [←hh.2 s hs]
      exact (h N).2.2.2 s hs i hi
  · unfold frame
    rw [if_neg hn]
    have hs:=step_nsupport xs q c hS
    refine ⟨Nat.two_pow_pos _,fun _ _=>Nat.two_pow_pos _,?_,?_⟩
    · intro i hi
      rw [weight_outside_ns _ _ hs hn]
      simp [zeroRow,digit]
    · intro s hsi i hi
      rw [weight_outside_ns _ _ hs hn]
      simp [zeroRow,digit]

theorem initialNSupport : NSupport frozen31 := by
  intro x hx
  simp [frozen31] at hx
  subst x
  decide

theorem initialFrameRep : PackedRep (frame initialPacked) frozen31 := by
  intro N
  unfold frame
  by_cases hn : N∈ns
  · rw [if_pos hn]
    exact initialPackedRep N
  · rw [if_neg hn]
    refine ⟨Nat.two_pow_pos _,fun _ _=>Nat.two_pow_pos _,?_,?_⟩
    · intro i hi
      rw [weight_outside_ns _ _ initialNSupport hn]
      simp [zeroRow,digit]
    · intro s hs i hi
      rw [weight_outside_ns _ _ initialNSupport hn]
      simp [zeroRow,digit]

/-- Frames are checked stage-by-stage: the result is a complete
per-key certificate (not merely a supplied scalar total). -/
def checkChain : (Nat→PackedRow)→List BudgetRow→List (Nat→PackedRow)→Bool
  | _,[],[]=>true
  | old,r::rs,new::zs=>frameCheck (frame old) new r.q r.c && checkChain new rs zs
  | _,_,_=>false

def lastFrame : (Nat→PackedRow)→List (Nat→PackedRow)→(Nat→PackedRow)
  | old,[]=>old
  | _,n::ns=>lastFrame n ns

theorem checkChain_sound (old : Nat→PackedRow) (xs : Sparse) (rs : List BudgetRow)
    (zs : List (Nat→PackedRow)) (z : Nat)
    (hRep : PackedRep (frame old) xs) (hU : Unique xs) (hV : ∀ x∈xs,KeyValid x.1)
    (hS : NSupport xs) (hZ : total xs≤z) (hEnd : eulerRun z rs<3*2^52)
    (hCap : ∀ r∈rs,GoodCap r) (h : checkChain old rs zs=true) :
    PackedRep (frame (lastFrame old zs)) (lawRun xs rs) := by
  induction rs generalizing old xs zs z with
  | nil=>
    cases zs with
    | nil=>exact hRep
    | cons a zs=>simp [checkChain] at h
  | cons r rs ih=>
    cases zs with
    | nil=>simp [checkChain] at h
    | cons new zs=>
      have hh := Bool.and_eq_true_iff.mp h
      have hz : total xs<3*2^52 := Nat.lt_of_le_of_lt (Nat.le_trans hZ (eulerRun_ge z (r::rs))) hEnd
      have hc:=hCap r (by simp)
      have hNext:=frameCheck_sound old new xs r.q r.c hRep hU hV hz hS
        hc.1 hc.2.1 hc.2.2.2 hh.1
      unfold lawRun lastFrame
      rw [List.foldl_cons]
      apply ih new _ zs (EP273.External42Budget.nextEuler z r.q r.c)
      · exact hNext
      · exact extStep_unique _ _ _ _ _ _ _ _
      · exact extStep_valid xs r.q r.c hc.2.1 hV
      · exact step_nsupport xs r.q r.c hS
      · exact total_sparse_euler xs 15015 240000 r.q r.c (2^52) 2048 z
          (by have hq:=hc.1; omega) hc.2.2.1 (by decide) hZ
      · exact hEnd
      · exact fun v hv=>hCap v (by simp [hv])
      · exact hh.2

theorem actual_chain_sound (k : Nat) (zs : List (Nat→PackedRow))
    (h : checkChain initialPacked (EP273.External42Budget.allRows.take k) zs=true) :
    PackedRep (frame (lastFrame initialPacked zs))
      (lawRun frozen31 (EP273.External42Budget.allRows.take k)) := by
  apply checkChain_sound _ _ _ _ (2^52)
    initialFrameRep initialUnique initialValid initialNSupport (by decide)
  · have h:=eulerRun_prefix (2^52) k EP273.External42Budget.allRows
    rw [actual_euler_end] at h
    exact Nat.lt_of_le_of_lt h (by decide)
  · intro r hr
    exact actual_goodcap r (List.mem_of_mem_take hr)
  · exact h

#print axioms ns_closed
#print axioms frameCheck_sound
#print axioms checkChain_sound
#print axioms actual_chain_sound
end EP273.PackedFrameCertificate

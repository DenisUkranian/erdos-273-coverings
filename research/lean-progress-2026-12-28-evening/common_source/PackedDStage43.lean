import PackedDConcrete

/-! Source-level packed D update and explicit E-overflow injection
from a verified exact sparse preceding stage. This avoids repeating
the large D residue loop for every output key. -/
namespace EP273.PackedDStage43
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
open EP273.External42Steps
open EP273.PackedLanes
open EP273.CRTWheelPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2000000
set_option autoImplicit false

def residueFactor (k : PriorKey) (N : Nat) : Nat :=
  match k.v with
  | .exact _=>0
  | .residue r=>if k.N=N then 2^(128*indexOf r) else 0

def packedResidue (rows : Sparse) (N : Nat) : Nat :=
  wt rows (fun x=>x.2*residueFactor x.1 N)

def packedRound (P a : Nat) : Nat :=
  ((P*a) >>> 52) &&& fastFloorMask 128 52 lanes

def packedDAdvance (previous : Sparse) (q c N : Nat) : Nat :=
  wt [0,1,2,3] (fun e=>
    if N%(e+1)=0 ∧ N≤2048 then
      let rounded := packedRound (packedResidue previous (N/(e+1)))
        (lowerAnnulus q c 1000 (2^52) e)
      wt (List.range (e+1)) (fun j=>wheelMultiply rounded 128 (q^j))
    else 0)

def eInjection (previous : Sparse) (q c N : Nat) : Nat :=
  packedResidue (contributions (EP273.External42Steps.exactRows previous)
    15015 240000 q c 1000 (2^52) 2048) N

def packedNext (previous : Sparse) (q c N : Nat) : Nat :=
  packedDAdvance previous q c N+eInjection previous q c N

/-- Packed residue aggregation is linear under the verified sparse
weight accumulator; insertion charges exactly one residue lane. -/
theorem packed_insert (rows : Sparse) (dest : PriorKey) (value N : Nat) :
    packedResidue (External42Steps.insert dest value rows) N=packedResidue rows N+
      packedResidue [(dest,value)] N := by
  induction rows with
  | nil =>
    by_cases h : value=0 <;> simp [External42Steps.insert,packedResidue,wt,h]
  | cons x xs ih =>
    by_cases h : x.1=dest
    · simp [External42Steps.insert,h,packedResidue,wt,Nat.add_mul,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp only [External42Steps.insert,h,if_false,packedResidue,wt]
      unfold packedResidue at ih
      rw [ih]
      simp [wt,Nat.add_assoc]

theorem packed_sumRows (rows start : Sparse) (N : Nat) :
    packedResidue (sumRows rows start) N=packedResidue start N+packedResidue rows N := by
  induction rows generalizing start with
  | nil => simp [sumRows,packedResidue,wt]
  | cons x xs ih =>
    unfold sumRows
    rw [List.foldl_cons]
    change packedResidue (sumRows xs (External42Steps.insert x.1 x.2 start)) N=_
    rw [ih,packed_insert]
    unfold packedResidue
    simp [wt,Nat.add_assoc]

def source43D : Sparse := [
  (⟨8,.residue 4421⟩,2956457583),
  (⟨8,.residue 4703⟩,3177762798),
  (⟨8,.residue 5216⟩,5213538104),
  (⟨8,.residue 6172⟩,5781203819),
  (⟨8,.residue 8683⟩,4036426089),
  (⟨8,.residue 12542⟩,2580963443),
  (⟨9,.residue 3994⟩,2790230749),
  (⟨9,.residue 8836⟩,3814783978),
  (⟨9,.residue 9304⟩,4687462556),
  (⟨12,.residue 1382⟩,5320942310),
  (⟨12,.residue 1916⟩,95369599),
  (⟨12,.residue 3139⟩,156248751),
  (⟨12,.residue 3646⟩,127159465),
  (⟨12,.residue 3994⟩,147262177),
  (⟨12,.residue 4421⟩,95369599),
  (⟨12,.residue 4703⟩,77506409),
  (⟨12,.residue 5216⟩,127159465),
  (⟨12,.residue 6172⟩,156248751),
  (⟨12,.residue 6187⟩,4023151502),
  (⟨12,.residue 8683⟩,130207293),
  (⟨12,.residue 8836⟩,222529064),
  (⟨12,.residue 9304⟩,286456044),
  (⟨12,.residue 12542⟩,69755768),
  (⟨12,.residue 12643⟩,77506409),
  (⟨12,.residue 13274⟩,4458086800),
  (⟨12,.residue 13604⟩,69755768),
  (⟨12,.residue 13918⟩,130207293),
  (⟨16,.residue 1382⟩,177364743),
  (⟨16,.residue 1916⟩,3178986),
  (⟨16,.residue 3139⟩,4340242),
  (⟨16,.residue 3646⟩,3178986),
  (⟨16,.residue 3994⟩,1937660),
  (⟨16,.residue 4421⟩,103757774),
  (⟨16,.residue 4703⟩,125773404),
  (⟨16,.residue 5216⟩,180543729),
  (⟨16,.residue 6172⟩,181704985),
  (⟨16,.residue 6187⟩,100578787),
  (⟨16,.residue 7853⟩,1937660),
  (⟨16,.residue 8683⟩,128175986),
  (⟨16,.residue 8836⟩,3178986),
  (⟨16,.residue 9304⟩,4340242),
  (⟨16,.residue 10658⟩,123835744),
  (⟨16,.residue 11038⟩,4340242),
  (⟨16,.residue 12542⟩,102516447),
  (⟨16,.residue 12643⟩,1937660),
  (⟨16,.residue 12812⟩,177364743),
  (⟨16,.residue 13274⟩,123835744),
  (⟨16,.residue 13427⟩,100578787),
  (⟨16,.residue 13604⟩,1937660),
  (⟨16,.residue 13918⟩,4340242),
  (⟨16,.residue 14351⟩,3178986),
  (⟨18,.residue 1382⟩,273588331),
  (⟨18,.residue 3694⟩,108733824),
  (⟨18,.residue 3994⟩,108733824),
  (⟨18,.residue 6089⟩,143809251),
  (⟨18,.residue 6187⟩,238512905),
  (⟨18,.residue 8836⟩,129779080),
  (⟨18,.residue 9304⟩,143809251),
  (⟨18,.residue 11617⟩,129779080),
  (⟨18,.residue 13274⟩,252543075),
  (⟨24,.residue 68⟩,3994701),
  (⟨24,.residue 1304⟩,2718345),
  (⟨24,.residue 1382⟩,16358789),
  (⟨24,.residue 1543⟩,3020384),
  (⟨24,.residue 1916⟩,3244477),
  (⟨24,.residue 3139⟩,4793641),
  (⟨24,.residue 3646⟩,4325969),
  (⟨24,.residue 3694⟩,5738729),
  (⟨24,.residue 3994⟩,5738729),
  (⟨24,.residue 4421⟩,5962822),
  (⟨24,.residue 4703⟩,7015085),
  (⟨24,.residue 5216⟩,9119610),
  (⟨24,.residue 6089⟩,8788343),
  (⟨24,.residue 6172⟩,9119610),
  (⟨24,.residue 6187⟩,13309175),
  (⟨24,.residue 8579⟩,4793641),
  (⟨24,.residue 8683⟩,7015085),
  (⟨24,.residue 8836⟩,7570446),
  (⟨24,.residue 9304⟩,8788343),
  (⟨24,.residue 10658⟩,7015085),
  (⟨24,.residue 10832⟩,3244477),
  (⟨24,.residue 11617⟩,7570446),
  (⟨24,.residue 12542⟩,5962822),
  (⟨24,.residue 12643⟩,3020384),
  (⟨24,.residue 12812⟩,9119610),
  (⟨24,.residue 13274⟩,14527072),
  (⟨24,.residue 13427⟩,5962822),
  (⟨24,.residue 13604⟩,2718345),
  (⟨24,.residue 13918⟩,3994701),
  (⟨24,.residue 14782⟩,4325969),
  (⟨27,.residue 1382⟩,3507542),
  (⟨27,.residue 3694⟩,3507542),
  (⟨27,.residue 3994⟩,3507542),
  (⟨27,.residue 6089⟩,3507542),
  (⟨27,.residue 6187⟩,3507542),
  (⟨27,.residue 8836⟩,3507542),
  (⟨27,.residue 9304⟩,3507542),
  (⟨27,.residue 9409⟩,3507542),
  (⟨27,.residue 11617⟩,3507542),
  (⟨27,.residue 13274⟩,3507542),
  (⟨32,.residue 68⟩,133156),
  (⟨32,.residue 1304⟩,75509),
  (⟨32,.residue 1382⟩,241305),
  (⟨32,.residue 1543⟩,75509),
  (⟨32,.residue 1916⟩,108149),
  (⟨32,.residue 2108⟩,133156),
  (⟨32,.residue 3139⟩,133156),
  (⟨32,.residue 3203⟩,75509),
  (⟨32,.residue 3646⟩,108149),
  (⟨32,.residue 3694⟩,75509),
  (⟨32,.residue 3994⟩,75509),
  (⟨32,.residue 4421⟩,183658),
  (⟨32,.residue 4703⟩,208665),
  (⟨32,.residue 5216⟩,241305),
  (⟨32,.residue 5462⟩,108149),
  (⟨32,.residue 6089⟩,133156),
  (⟨32,.residue 6172⟩,241305),
  (⟨32,.residue 6187⟩,183658),
  (⟨32,.residue 7853⟩,75509),
  (⟨32,.residue 8579⟩,133156),
  (⟨32,.residue 8683⟩,208665),
  (⟨32,.residue 8836⟩,108149),
  (⟨32,.residue 9304⟩,133156),
  (⟨32,.residue 10658⟩,208665),
  (⟨32,.residue 10832⟩,108149),
  (⟨32,.residue 11038⟩,133156),
  (⟨32,.residue 11617⟩,108149),
  (⟨32,.residue 12542⟩,183658),
  (⟨32,.residue 12643⟩,75509),
  (⟨32,.residue 12812⟩,241305),
  (⟨32,.residue 13274⟩,208665),
  (⟨32,.residue 13427⟩,183658),
  (⟨32,.residue 13604⟩,75509),
  (⟨32,.residue 13918⟩,133156),
  (⟨32,.residue 14351⟩,108149),
  (⟨32,.residue 14782⟩,108149),
  (⟨36,.residue 68⟩,97431),
  (⟨36,.residue 1304⟩,87688),
  (⟨36,.residue 1382⟩,302037),
  (⟨36,.residue 1543⟩,97431),
  (⟨36,.residue 1916⟩,87688),
  (⟨36,.residue 2788⟩,97431),
  (⟨36,.residue 3139⟩,116918),
  (⟨36,.residue 3646⟩,116918),
  (⟨36,.residue 3694⟩,302037),
  (⟨36,.residue 3994⟩,302037),
  (⟨36,.residue 4421⟩,87688),
  (⟨36,.residue 4703⟩,97431),
  (⟨36,.residue 5216⟩,116918),
  (⟨36,.residue 6089⟩,302037),
  (⟨36,.residue 6172⟩,116918),
  (⟨36,.residue 6187⟩,302037),
  (⟨36,.residue 6394⟩,116918),
  (⟨36,.residue 8579⟩,116918),
  (⟨36,.residue 8683⟩,97431),
  (⟨36,.residue 8836⟩,302037),
  (⟨36,.residue 9304⟩,302037),
  (⟨36,.residue 9409⟩,302037),
  (⟨36,.residue 10394⟩,87688),
  (⟨36,.residue 10658⟩,97431),
  (⟨36,.residue 10832⟩,87688),
  (⟨36,.residue 11617⟩,302037),
  (⟨36,.residue 12542⟩,87688),
  (⟨36,.residue 12643⟩,97431),
  (⟨36,.residue 12812⟩,116918),
  (⟨36,.residue 13274⟩,302037),
  (⟨36,.residue 13427⟩,87688),
  (⟨36,.residue 13604⟩,87688),
  (⟨36,.residue 13918⟩,97431),
  (⟨36,.residue 14782⟩,116918),
  (⟨48,.residue 68⟩,5682),
  (⟨48,.residue 1304⟩,5358),
  (⟨48,.residue 1382⟩,8605),
  (⟨48,.residue 1543⟩,5682),
  (⟨48,.residue 1916⟩,5358),
  (⟨48,.residue 2108⟩,3247),
  (⟨48,.residue 2788⟩,5682),
  (⟨48,.residue 3139⟩,6169),
  (⟨48,.residue 3203⟩,2435),
  (⟨48,.residue 3646⟩,6169),
  (⟨48,.residue 3694⟩,8605),
  (⟨48,.residue 3994⟩,8605),
  (⟨48,.residue 4421⟩,5358),
  (⟨48,.residue 4703⟩,5682),
  (⟨48,.residue 5216⟩,6169),
  (⟨48,.residue 5462⟩,2922),
  (⟨48,.residue 6089⟩,8605),
  (⟨48,.residue 6172⟩,6169),
  (⟨48,.residue 6187⟩,8605),
  (⟨48,.residue 6394⟩,6169),
  (⟨48,.residue 6899⟩,2922),
  (⟨48,.residue 7853⟩,2435),
  (⟨48,.residue 8579⟩,6169),
  (⟨48,.residue 8683⟩,5682),
  (⟨48,.residue 8836⟩,8605),
  (⟨48,.residue 9203⟩,2435),
  (⟨48,.residue 9304⟩,8605),
  (⟨48,.residue 9409⟩,8605),
  (⟨48,.residue 10394⟩,5358),
  (⟨48,.residue 10658⟩,5682),
  (⟨48,.residue 10832⟩,5358),
  (⟨48,.residue 11038⟩,3247),
  (⟨48,.residue 11353⟩,3247),
  (⟨48,.residue 11617⟩,8605),
  (⟨48,.residue 12542⟩,5358),
  (⟨48,.residue 12643⟩,5682),
  (⟨48,.residue 12812⟩,6169),
  (⟨48,.residue 13274⟩,8605),
  (⟨48,.residue 13427⟩,5358),
  (⟨48,.residue 13604⟩,5358),
  (⟨48,.residue 13918⟩,5682),
  (⟨48,.residue 14351⟩,2922),
  (⟨48,.residue 14782⟩,6169),
  (⟨64,.residue 8⟩,81),
  (⟨64,.residue 68⟩,81),
  (⟨64,.residue 1304⟩,81),
  (⟨64,.residue 1382⟩,81),
  (⟨64,.residue 1543⟩,81),
  (⟨64,.residue 1916⟩,81),
  (⟨64,.residue 2108⟩,81),
  (⟨64,.residue 2788⟩,81),
  (⟨64,.residue 3139⟩,81),
  (⟨64,.residue 3203⟩,81),
  (⟨64,.residue 3646⟩,81),
  (⟨64,.residue 3694⟩,81),
  (⟨64,.residue 3994⟩,81),
  (⟨64,.residue 4421⟩,81),
  (⟨64,.residue 4703⟩,81),
  (⟨64,.residue 5216⟩,81),
  (⟨64,.residue 5462⟩,81),
  (⟨64,.residue 6089⟩,81),
  (⟨64,.residue 6172⟩,81),
  (⟨64,.residue 6187⟩,81),
  (⟨64,.residue 6394⟩,81),
  (⟨64,.residue 6899⟩,81),
  (⟨64,.residue 7853⟩,81),
  (⟨64,.residue 8579⟩,81),
  (⟨64,.residue 8683⟩,81),
  (⟨64,.residue 8836⟩,81),
  (⟨64,.residue 9203⟩,81),
  (⟨64,.residue 9304⟩,81),
  (⟨64,.residue 9409⟩,81),
  (⟨64,.residue 10394⟩,81),
  (⟨64,.residue 10658⟩,81),
  (⟨64,.residue 10832⟩,81),
  (⟨64,.residue 11038⟩,81),
  (⟨64,.residue 11353⟩,81),
  (⟨64,.residue 11617⟩,81),
  (⟨64,.residue 12542⟩,81),
  (⟨64,.residue 12643⟩,81),
  (⟨64,.residue 12812⟩,81),
  (⟨64,.residue 13274⟩,81),
  (⟨64,.residue 13427⟩,81),
  (⟨64,.residue 13604⟩,81),
  (⟨64,.residue 13918⟩,81),
  (⟨64,.residue 14351⟩,81),
  (⟨64,.residue 14782⟩,81)]
theorem actualD8 : packedNext frozen41 41 1250 8=packedResidue source43D 8 := by decide
theorem actualD9 : packedNext frozen41 41 1250 9=packedResidue source43D 9 := by decide
theorem actualD12 : packedNext frozen41 41 1250 12=packedResidue source43D 12 := by decide
theorem actualD16 : packedNext frozen41 41 1250 16=packedResidue source43D 16 := by decide
theorem actualD18 : packedNext frozen41 41 1250 18=packedResidue source43D 18 := by decide
theorem actualD24 : packedNext frozen41 41 1250 24=packedResidue source43D 24 := by decide
theorem actualD27 : packedNext frozen41 41 1250 27=packedResidue source43D 27 := by decide
theorem actualD32 : packedNext frozen41 41 1250 32=packedResidue source43D 32 := by decide
theorem actualD36 : packedNext frozen41 41 1250 36=packedResidue source43D 36 := by decide
theorem actualD48 : packedNext frozen41 41 1250 48=packedResidue source43D 48 := by decide
theorem actualD64 : packedNext frozen41 41 1250 64=packedResidue source43D 64 := by decide
#print axioms packed_sumRows
#print axioms packed_insert
#print axioms actualD8
#print axioms actualD9
#print axioms actualD12
#print axioms actualD16
#print axioms actualD18
#print axioms actualD24
#print axioms actualD27
#print axioms actualD32
#print axioms actualD36
#print axioms actualD48
#print axioms actualD64
end EP273.PackedDStage43

import PrefixStepReplay
import External42Budget

/-! External42 common.cpp uses a fixed VMAX=240000, K=2048 and rounds
both E and D per-source BEFORE fanout; it is not the older grouped-D
raw1117 law. Here is its direct sparse accumulator checker, and actual
source replay receipts for the initial transitions. -/
namespace EP273.External42Steps
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PrefixStepReplay
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def insert (dest : PriorKey) (value : Nat) : Sparse→Sparse
  | []=>if value=0 then [] else [(dest,value)]
  | x::xs=>if x.1=dest then (dest,x.2+value)::xs else x::insert dest value xs

theorem weight_insert (rows : Sparse) (dest key : PriorKey) (value : Nat) :
    weight (insert dest value rows) key=
      weight rows key+(if dest=key then value else 0) := by
  induction rows with
  | nil =>
    by_cases hv : value=0 <;> by_cases hk : dest=key <;> simp [insert,weight,wt,hv,hk]
  | cons x xs ih =>
    by_cases he : x.1=dest
    · simp only [insert,he,if_true,weight,wt]
      by_cases hk : dest=key
      · simp [hk,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · simp [hk]
    · simp only [insert,he,if_false,weight,wt]
      have HH := ih
      unfold weight at HH
      rw [HH]
      simp [Nat.add_assoc]

def sumRows (terms : Sparse) (start : Sparse) : Sparse :=
  terms.foldl (fun rows x => insert x.1 x.2 rows) start

theorem weight_sumRows (terms start : Sparse) (key : PriorKey) :
    weight (sumRows terms start) key=weight start key+weight terms key := by
  induction terms generalizing start with
  | nil => simp [sumRows,weight,wt]
  | cons x xs ih =>
    unfold sumRows
    rw [List.foldl_cons]
    change weight (sumRows xs (insert x.1 x.2 start)) key=_
    rw [ih,weight_insert]
    unfold weight
    simp [wt,Nat.add_assoc]

def contributions (rows : Sparse) (W cut q c d S K : Nat) : Sparse :=
  rows.flatMap (fun x=>
    [0,1,2,3].flatMap (fun e=>
      if x.1.N*(e+1)≤K then
        (List.range (e+1)).map (fun j=>
          (nextKey W cut q e j x.1,roundedProduct x.2 (lowerAnnulus q c d S e) S))
      else []))

def extStep (rows : Sparse) (W cut q c d S K : Nat) : Sparse :=
  sumRows (contributions rows W cut q c d S K) []

/-- Exactly the sum of all rounded source contributions, with
collision multiplicities preserved. No grouped-before-floor change. -/
theorem extStep_weight (rows : Sparse) (W cut q c d S K : Nat) (key : PriorKey) :
    weight (extStep rows W cut q c d S K) key=
      weight (contributions rows W cut q c d S K) key := by
  unfold extStep
  rw [weight_sumRows]
  simp [weight,wt]

/-- A lowered mass per source and each valuation atom remains a lower
mass after all actual source fanout and collision aggregation. -/
theorem extContribution_sound (terms : List StepRow) (key : PriorKey) (S : Nat) :
    S*stepBucket terms key S≤exactBucket terms key :=
  stepBucket_sound terms key S

def sameRows (lhs rhs : Sparse) : Bool :=
  (lhs.all (fun x=>decide (weight rhs x.1=weight lhs x.1))) &&
    (rhs.all (fun x=>decide (weight lhs x.1=weight rhs x.1)))

def exactRows (xs : Sparse) : Sparse := xs.filter (fun x=>isExact x.1)
def residueRows (xs : Sparse) : Sparse := xs.filter (fun x=>!isExact x.1)
def total (xs : Sparse) : Nat := wt xs Prod.snd

def frozen31 : Sparse := [
  (⟨1,.exact 1⟩,4503599627370496)]
def frozen37 : Sparse := [
  (⟨1,.exact 1⟩,4329266738569057),
  (⟨2,.exact 1⟩,168709247227198),
  (⟨2,.exact 31⟩,168709247227198),
  (⟨3,.exact 1⟩,5442233781522),
  (⟨3,.exact 31⟩,5442233781522),
  (⟨3,.exact 961⟩,5442233781522),
  (⟨4,.exact 1⟩,181407792717),
  (⟨4,.exact 31⟩,181407792717),
  (⟨4,.exact 961⟩,181407792717),
  (⟨4,.exact 29791⟩,181407792717)]
def frozen41 : Sparse := [
  (⟨1,.exact 1⟩,4183007727130912),
  (⟨2,.exact 1⟩,305315675679607),
  (⟨2,.exact 37⟩,142306065183058),
  (⟨3,.exact 1⟩,9104484401957),
  (⟨3,.exact 37⟩,3846109869811),
  (⟨3,.exact 1369⟩,3846109869811),
  (⟨4,.exact 1⟩,5827708031028),
  (⟨4,.exact 37⟩,5652428879957),
  (⟨4,.exact 1369⟩,106836385272),
  (⟨4,.exact 50653⟩,106836385272),
  (⟨6,.exact 1⟩,328770958707),
  (⟨6,.exact 37⟩,328770958707),
  (⟨6,.exact 1369⟩,149880878234),
  (⟨8,.exact 1⟩,10126360410),
  (⟨8,.exact 37⟩,10126360410),
  (⟨8,.exact 1369⟩,4163357728),
  (⟨8,.exact 50653⟩,4163357728),
  (⟨2,.exact 31⟩,163009610496549),
  (⟨4,.exact 31⟩,5720871645756),
  (⟨4,.exact 1147⟩,5545592494685),
  (⟨6,.exact 31⟩,328770958707),
  (⟨6,.exact 1147⟩,328770958707),
  (⟨6,.exact 42439⟩,149880878234),
  (⟨8,.exact 31⟩,10126360410),
  (⟨8,.exact 1147⟩,10126360410),
  (⟨8,.exact 42439⟩,4163357728),
  (⟨8,.residue 8683⟩,4163357728),
  (⟨9,.exact 1⟩,4834867039),
  (⟨9,.exact 37⟩,4834867039),
  (⟨9,.exact 1369⟩,4834867039),
  (⟨12,.exact 1⟩,295464096),
  (⟨12,.exact 37⟩,295464096),
  (⟨12,.exact 1369⟩,295464096),
  (⟨12,.exact 50653⟩,134301862),
  (⟨3,.exact 31⟩,5258374532146),
  (⟨9,.exact 31⟩,4834867039),
  (⟨9,.exact 1147⟩,4834867039),
  (⟨9,.exact 42439⟩,4834867039),
  (⟨12,.exact 31⟩,295464096),
  (⟨12,.exact 1147⟩,295464096),
  (⟨12,.exact 42439⟩,295464096),
  (⟨12,.residue 8683⟩,134301862),
  (⟨3,.exact 961⟩,5258374532146),
  (⟨6,.exact 961⟩,178890080473),
  (⟨6,.exact 35557⟩,178890080473),
  (⟨9,.exact 961⟩,4834867039),
  (⟨9,.exact 35557⟩,4834867039),
  (⟨9,.residue 9304⟩,4834867039),
  (⟨12,.exact 961⟩,295464096),
  (⟨12,.exact 35557⟩,295464096),
  (⟨12,.residue 9304⟩,295464096),
  (⟨12,.residue 13918⟩,134301862),
  (⟨16,.exact 1⟩,4476728),
  (⟨16,.exact 37⟩,4476728),
  (⟨16,.exact 1369⟩,4476728),
  (⟨16,.exact 50653⟩,4476728),
  (⟨16,.exact 31⟩,4476728),
  (⟨16,.exact 1147⟩,4476728),
  (⟨16,.exact 42439⟩,4476728),
  (⟨16,.residue 8683⟩,4476728),
  (⟨4,.exact 961⟩,175279151071),
  (⟨8,.exact 961⟩,5963002682),
  (⟨8,.exact 35557⟩,5963002682),
  (⟨16,.exact 961⟩,4476728),
  (⟨16,.exact 35557⟩,4476728),
  (⟨16,.residue 9304⟩,4476728),
  (⟨16,.residue 13918⟩,4476728),
  (⟨4,.exact 29791⟩,175279151071),
  (⟨8,.exact 29791⟩,5963002682),
  (⟨8,.residue 6172⟩,5963002682),
  (⟨12,.exact 29791⟩,161162234),
  (⟨12,.residue 6172⟩,161162234),
  (⟨12,.residue 3139⟩,161162234),
  (⟨16,.exact 29791⟩,4476728),
  (⟨16,.residue 6172⟩,4476728),
  (⟨16,.residue 3139⟩,4476728),
  (⟨16,.residue 11038⟩,4476728)]
theorem exact_step37 : extStep frozen31 15015 240000 31 1200 1000 (2^52) 2048=frozen37 := by decide
theorem exact_step41 : extStep frozen37 15015 240000 37 1250 1000 (2^52) 2048=frozen41 := by decide

theorem exact_step37_E : total (exactRows frozen37)=4683737565538887 := by decide
theorem exact_step37_D : total (residueRows frozen37)=0 := by decide
theorem exact_step41_E : total (exactRows frozen41)=4846348256975677 := by decide
theorem exact_step41_D : total (residueRows frozen41)=15874480105 := by decide

#print axioms weight_insert
#print axioms weight_sumRows
#print axioms extStep_weight
#print axioms exact_step37
#print axioms exact_step41
#print axioms exact_step41_E
#print axioms exact_step41_D
end EP273.External42Steps

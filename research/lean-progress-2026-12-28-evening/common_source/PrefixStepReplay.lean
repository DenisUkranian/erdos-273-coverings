import PrefixRecurrence
import PrefixBudget

/-! Executable sparse replay of the actual first stages of the
independently audited raw E/D ledger. This demonstrates that the
sound transition theorem checks real source rows, not just examples
with unrelated toy numbers. -/
namespace EP273.PrefixStepReplay
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def dedup {α : Type} [DecidableEq α] : List α→List α
  | []=>[]
  | x::xs=>if x∈xs then dedup xs else x::dedup xs

theorem dedup_mem {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x∈dedup xs↔x∈xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a xs ih =>
    unfold dedup
    by_cases h : a∈xs
    · simp only [h,if_true,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · intro ht
        rcases ht with e|hm
        · exact e ▸ h
        · exact hm
    · simp [h,ih]

theorem dedup_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons a xs ih =>
    unfold dedup
    split
    · exact ih
    · rw [List.nodup_cons]
      refine ⟨?_,ih⟩
      rw [dedup_mem]
      assumption

abbrev Sparse := List (PriorKey×Nat)

def weight (rows : Sparse) (k : PriorKey) : Nat :=
  wt rows (fun x => if x.1=k then x.2 else 0)

def sourceKeys (rows : Sparse) : List PriorKey := dedup (rows.map Prod.fst)

def destKeys (rows : Sparse) (W cut q K : Nat) : List PriorKey :=
  dedup (([0,1,2,3].flatMap (fun e =>
    (fanout (sourceKeys rows) W cut q e).map Prod.snd)).filter (fun k => decide (k.N≤K)))

theorem destKeys_nodup (rows : Sparse) (W cut q K : Nat) :
    (destKeys rows W cut q K).Nodup := dedup_nodup _

def step (rows : Sparse) (W cut q c d S K : Nat) : Sparse :=
  ((destKeys rows W cut q K).map (fun k =>
    (k,retainedStep (sourceKeys rows) (weight rows) W cut q S K
       (lowerAnnulus q c d S) k))).filter (fun x => decide (0<x.2))

/-- Any positive output entry from the executable sparse recurrence
inherits the exact round soundness theorem, for every true source
weight/materialized cap law above the represented atom weights. -/
theorem step_entry_sound (rows : Sparse) (W cut q c d S K : Nat)
    (actual : PriorKey→Nat) (b : Nat→Nat)
    (hw : ∀ k,weight rows k≤actual k) (hb : ∀ e,lowerAnnulus q c d S e≤b e)
    (x : PriorKey×Nat) (hx : x∈step rows W cut q c d S K) :
    S*x.2≤idealStep (sourceKeys rows) actual W cut q b x.1 := by
  unfold step at hx
  obtain ⟨hmem,_⟩ := List.mem_filter.mp hx
  obtain ⟨k,_,he⟩ := List.mem_map.mp hmem
  rw [←he]
  exact retainedStep_sound _ _ actual W cut q S K _ b k hw hb

def exactRows (xs : Sparse) : Sparse := xs.filter (fun x => isExact x.1)
def residueRows (xs : Sparse) : Sparse := xs.filter (fun x => !isExact x.1)
def totalWeight (xs : Sparse) : Nat := wt xs Prod.snd

def row31 : Sparse := [(⟨1,.exact 1⟩,4294967296)]
def row37 : Sparse := step row31 15015 2000 31 1200 1000 (2^32) 128
def row41 : Sparse := step row37 15015 2000 37 1250 1000 (2^32) 128

def archivedE37 : Sparse := [
  (⟨1,.exact 1⟩,4128710497),
  (⟨2,.exact 1⟩,160893676),
  (⟨2,.exact 31⟩,160893676),
  (⟨3,.exact 1⟩,5190118),
  (⟨3,.exact 31⟩,5190118),
  (⟨3,.exact 961⟩,5190118),
  (⟨4,.exact 1⟩,173003),
  (⟨4,.exact 31⟩,173003),
  (⟨4,.exact 961⟩,173003)]
theorem exactE37_count : (exactRows row37).length = archivedE37.length := by decide
theorem exactE37_entries : archivedE37.all (fun x => decide (weight row37 x.1=x.2))=true := by decide
def archivedE41 : Sparse := [
  (⟨1,.exact 1⟩,3989227033),
  (⟨2,.exact 1⟩,291171717),
  (⟨2,.exact 31⟩,155458078),
  (⟨2,.exact 37⟩,135713639),
  (⟨3,.exact 1⟩,8682711),
  (⟨3,.exact 31⟩,5014776),
  (⟨3,.exact 37⟩,3667935),
  (⟨3,.exact 961⟩,5014776),
  (⟨3,.exact 1369⟩,3667935),
  (⟨4,.exact 1⟩,5557733),
  (⟨4,.exact 31⟩,5455847),
  (⟨4,.exact 37⟩,5390575),
  (⟨4,.exact 961⟩,167158),
  (⟨4,.exact 1147⟩,5288689),
  (⟨4,.exact 1369⟩,101886),
  (⟨6,.exact 1⟩,313539),
  (⟨6,.exact 31⟩,313539),
  (⟨6,.exact 37⟩,313539),
  (⟨6,.exact 961⟩,170602),
  (⟨6,.exact 1147⟩,313539),
  (⟨6,.exact 1369⟩,142937),
  (⟨8,.exact 1⟩,9656),
  (⟨8,.exact 31⟩,9656),
  (⟨8,.exact 37⟩,9656),
  (⟨8,.exact 961⟩,5686),
  (⟨8,.exact 1147⟩,9656),
  (⟨8,.exact 1369⟩,3970),
  (⟨9,.exact 1⟩,4610),
  (⟨9,.exact 31⟩,4610),
  (⟨9,.exact 37⟩,4610),
  (⟨9,.exact 961⟩,4610),
  (⟨9,.exact 1147⟩,4610),
  (⟨9,.exact 1369⟩,4610),
  (⟨12,.exact 1⟩,281),
  (⟨12,.exact 31⟩,281),
  (⟨12,.exact 37⟩,281),
  (⟨12,.exact 961⟩,281),
  (⟨12,.exact 1147⟩,281),
  (⟨12,.exact 1369⟩,281),
  (⟨16,.exact 1⟩,4),
  (⟨16,.exact 31⟩,4),
  (⟨16,.exact 37⟩,4),
  (⟨16,.exact 961⟩,4),
  (⟨16,.exact 1147⟩,4),
  (⟨16,.exact 1369⟩,4)]
theorem exactE41_count : (exactRows row41).length = archivedE41.length := by decide
theorem exactE41_entries : archivedE41.all (fun x => decide (weight row41 x.1=x.2))=true := by decide
theorem stage37_E : totalWeight (exactRows row37)=4466587212 := by decide
theorem stage37_D : totalWeight (residueRows row37)=173003 := by decide
theorem stage41_E : totalWeight (exactRows row41)=4621225833 := by decide
theorem stage41_D : totalWeight (residueRows row41)=627107 := by decide

#print axioms dedup_nodup
#print axioms step_entry_sound
#print axioms exactE37_entries
#print axioms exactE41_entries
#print axioms stage37_E
#print axioms stage37_D
#print axioms stage41_E
#print axioms stage41_D
end EP273.PrefixStepReplay

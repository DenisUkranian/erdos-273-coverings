import PackedStageSound

/-! Arithmetic bounds for the packed stage. They discharge the
no-carry premises using concrete source mass bounds, not numeric
packed-word comparison. -/
namespace EP273.PackedStageBudgets
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
open EP273.PackedStageSound
set_option autoImplicit false

theorem wt_length_bound {α : Type} (xs : List α) (f : α→Nat) (B : Nat)
    (h : ∀ x∈xs,f x≤B) : wt xs f≤xs.length*B := by
  induction xs with
  | nil=>simp [wt]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [wt,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem ecandidates_len (x : PackedRow) (q j : Nat) :
    (ecandidates x q j).length=17 := by simp [ecandidates]

theorem ecandidates_lane_bound (x : PackedRow) (q j i B : Nat) (hi : i<lanes)
    (hD : digit x.D 128 i≤B) (hE : ∀ s<16,digit (x.E s) 128 i≤B) :
    wt (ecandidates x q j) (fun P=>digit P 128 i)≤17*B := by
  rw [←ecandidates_len x q j]
  apply wt_length_bound
  intro P hP
  simp only [ecandidates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at hP
  rcases hP with (h|h)|⟨s,hs,h⟩
  · rwa [←h] at hD
  · rw [h]
    unfold EP273.SlotRouting.overflowMask0
    rw [mask_digit _ _ _ _ _ hi (by decide)]
    split
    · exact hE 0 (by decide)
    · omega
  · rw [←h]
    apply hE
    have hh:=List.mem_range'_1.mp hs
    omega

theorem source_no_carry (x : PackedRow) (q j : Nat)
    (hD : ∀ i<lanes,digit x.D 128 i≤3*2^52)
    (hE : ∀ s<16,∀ i<lanes,digit (x.E s) 128 i≤3*2^52) :
    ∀ i<lanes,wt (ecandidates x q j) (fun P=>digit P 128 i)<2^128 := by
  intro i hi
  have hh:=ecandidates_lane_bound x q j i (3*2^52) hi (hD i hi) (fun s hs=>hE s hs i hi)
  exact Nat.lt_of_le_of_lt hh (by decide)

theorem stageTerms_len (old : Nat→PackedRow) (q c N : Nat) :
    (stageTerms old q c N).length≤10 := by
  unfold stageTerms
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
  split <;> split <;> split <;> split <;> simp

theorem stage_no_carry (old : Nat→PackedRow) (q c N : Nat)
    (f : PackedRow→Nat)
    (h : ∀ x∈stageTerms old q c N,∀ i<lanes,digit (f x) 128 i≤51*2^52) :
    ∀ i<lanes,wt (stageTerms old q c N) (fun x=>digit (f x) 128 i)<2^128 := by
  intro i hi
  have hh:=wt_length_bound (stageTerms old q c N) (fun x=>digit (f x) 128 i)
    (51*2^52) (fun x hx=>h x hx i hi)
  have hlen:=Nat.mul_le_mul_right (51*2^52) (stageTerms_len old q c N)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hh hlen) (by decide)

#print axioms source_no_carry
#print axioms stageTerms_len
#print axioms stage_no_carry
end EP273.PackedStageBudgets

import PackedLawRow

/-! End-to-end packed stage summation: multiply/floor per source
before fanout, route with exact E/D masks, add all destination
contributions lane by lane. Explicit lane width and budget premises
are part of the certificate, not assertions from a native hash. -/
namespace EP273.PackedStageSound
open EP273.ConditionalHinge
open EP273.PrefixCore
open EP273.PrefixRecurrence
open EP273.PackedLanes
open EP273.CRTWheelPacked
open EP273.PackedRowTransport
open EP273.PackedLawRow
set_option autoImplicit false

def roundWord (P a : Nat) : Nat :=
  ((P*a)>>>52) &&& fastFloorMask 128 52 lanes

theorem roundWord_digit (P a i : Nat)
    (hp : P<2^(128*lanes)) (hi : i<lanes)
    (hm : ∀ j<lanes,digit P 128 j*a<2^128) :
    digit (roundWord P a) 128 i=digit P 128 i*a/(2^52) := by
  let xs:=unpack P 128 lanes
  have hpack : pack 128 xs=P := pack_unpack P 128 lanes (by decide) hp
  have hlen : xs.length=lanes := by simp [xs,unpack]
  have hbound : ∀ x∈xs,x*a<2^128 := by
    intro x h
    change x∈(List.range lanes).map (fun j=>digit P 128 j) at h
    obtain ⟨j,hj,he⟩:=List.mem_map.mp h
    rw [←he]
    exact hm j (List.mem_range.mp hj)
  have hh:=packedRound_digit 128 52 a i xs (by decide) hbound
  rw [hpack,hlen] at hh
  unfold packedShiftFloor at hh
  rw [←fastFloorMask_correct _ _ _ (by decide)] at hh
  unfold roundWord
  rw [hh]
  unfold xs unpack
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simp [hi])]
  simp

theorem roundWord_concrete_digit (P a i : Nat)
    (hp : P<2^(128*lanes)) (hi : i<lanes)
    (hm : ∀ j<lanes,digit P 128 j<3*2^52) (ha : a≤2^52) :
    digit (roundWord P a) 128 i=digit P 128 i*a/(2^52) :=
  roundWord_digit P a i hp hi (fun j hj=>concrete_lane_fit _ _ (hm j hj) ha)

theorem rowRound_D (x : PackedRow) (a i : Nat)
    (hp : x.D<2^(128*lanes)) (hi : i<lanes)
    (hm : ∀ j<lanes,digit x.D 128 j<3*2^52) (ha : a≤2^52) :
    digit (rowRound x a).D 128 i=digit x.D 128 i*a/(2^52) :=
  roundWord_concrete_digit x.D a i hp hi hm ha

theorem rowRound_E (x : PackedRow) (a s i : Nat)
    (hp : x.E s<2^(128*lanes)) (hi : i<lanes)
    (hm : ∀ j<lanes,digit (x.E s) 128 j<3*2^52) (ha : a≤2^52) :
    digit ((rowRound x a).E s) 128 i=digit (x.E s) 128 i*a/(2^52) :=
  roundWord_concrete_digit (x.E s) a i hp hi hm ha

theorem fold_D (xs : List PackedRow) (z : PackedRow) :
    (xs.foldl addRow z).D=z.D+wt xs PackedRow.D := by
  induction xs generalizing z with
  | nil=>simp [wt]
  | cons x xs ih=>simp only [List.foldl_cons,ih,addRow,wt,Nat.add_assoc]

theorem fold_E (xs : List PackedRow) (z : PackedRow) (s : Nat) :
    (xs.foldl addRow z).E s=z.E s+wt xs (fun x=>x.E s) := by
  induction xs generalizing z with
  | nil=>simp [wt]
  | cons x xs ih=>simp only [List.foldl_cons,ih,addRow,wt,Nat.add_assoc]

theorem sumRow_D_word (xs : List PackedRow) : (sumRow xs).D=wt xs PackedRow.D := by
  unfold sumRow
  rw [fold_D]
  simp [zeroRow]
theorem sumRow_E_word (xs : List PackedRow) (s : Nat) :
    (sumRow xs).E s=wt xs (fun x=>x.E s) := by
  unfold sumRow
  rw [fold_E]
  simp [zeroRow]

theorem wt_map {α β : Type} (xs : List α) (f : α→β) (g : β→Nat) :
    wt (xs.map f) g=wt xs (fun x=>g (f x)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [wt,ih]

theorem sumRow_digit (xs : List PackedRow) (f : PackedRow→Nat) (P i : Nat)
    (hw : P=wt xs f) (hi : i<lanes)
    (hP : ∀ x∈xs,f x<2^(128*lanes))
    (hB : ∀ j<lanes,wt xs (fun x=>digit (f x) 128 j)<2^128) :
    digit P 128 i=wt xs (fun x=>digit (f x) 128 i) := by
  have he : wt (xs.map f) (fun x=>x)=wt xs f := wt_map xs f id
  rw [hw,←he]
  rw [digit_sum_exact _ _ lanes _ (by decide) (by
    intro v hv
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hv
    rw [←he]
    exact hP x hx) (by
    intro j hj
    rw [wt_map]
    exact hB j hj) hi,wt_map]

def stageTerms (old : Nat→PackedRow) (q c N : Nat) : List PackedRow :=
  [0,1,2,3].flatMap (fun e=>
    if N%(e+1)=0 ∧ N≤2048 then
      let rounded:=rowRound (old (N/(e+1))) (lowerAnnulus q c 1000 (2^52) e)
      (List.range (e+1)).map (fun j=>route rounded q j)
    else [])

theorem stageTerms_eq (old : Nat→PackedRow) (q c N : Nat) :
    stageRow old q c N=sumRow (stageTerms old q c N) := rfl

/-- Exact packed D stage aggregation. Each term is already the
per-source rounded route_D_digit term; no further rounding is made. -/
theorem stage_D_digit (old : Nat→PackedRow) (q c N i : Nat)
    (hi : i<lanes) (hP : ∀ x∈stageTerms old q c N,x.D<2^(128*lanes))
    (hB : ∀ j<lanes,wt (stageTerms old q c N) (fun x=>digit x.D 128 j)<2^128) :
    digit (stageRow old q c N).D 128 i=
      wt (stageTerms old q c N) (fun x=>digit x.D 128 i) := by
  rw [stageTerms_eq]
  exact sumRow_digit _ PackedRow.D _ _ (sumRow_D_word _) hi hP hB

/-- Exact packed E stage aggregation for any retained target slot. -/
theorem stage_E_digit (old : Nat→PackedRow) (q c N s i : Nat)
    (hi : i<lanes) (hP : ∀ x∈stageTerms old q c N,x.E s<2^(128*lanes))
    (hB : ∀ j<lanes,wt (stageTerms old q c N) (fun x=>digit (x.E s) 128 j)<2^128) :
    digit ((stageRow old q c N).E s) 128 i=
      wt (stageTerms old q c N) (fun x=>digit (x.E s) 128 i) := by
  rw [stageTerms_eq]
  exact sumRow_digit _ (fun x=>x.E s) _ _ (sumRow_E_word _ _) hi hP hB

#print axioms roundWord_digit
#print axioms roundWord_concrete_digit
#print axioms rowRound_D
#print axioms rowRound_E
#print axioms stage_D_digit
#print axioms stage_E_digit
end EP273.PackedStageSound

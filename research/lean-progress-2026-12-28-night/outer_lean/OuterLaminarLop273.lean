import OuterLopProduct273
import OuterLopsidedLLL273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def lopQueryGate (S : List Nat) (g : Nat→Nat→Bool) (p y : Nat) : Bool :=
  if S.contains p then g p y else true

def lopConflict (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (e : Nat) : Bool :=
  (L.support e).any (fun p=>S.contains p && !(L.space.atoms p).any (fun y=>g p y && localGate L e p y))

def LaminarSets (a b : Nat→Bool) : Prop :=
  (∀ y,a y=true→b y=true) ∨ (∀ y,b y=true→a y=true) ∨ (∀ y,a y=true→b y=false)

def LaminarQuery (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (F : List Nat) : Prop :=
  ∀ e∈F,∀ p∈S,p∈L.support e→LaminarSets (g p) (localGate L e p)

/-- At a shared coordinate, nonconflict excludes the disjoint alternative. -/
theorem lop_nonconflict_intersect (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (e p : Nat)
    (hp : p∈S) (he : p∈L.support e) (hc : lopConflict L S g e=false) :
    ∃ y,g p y=true ∧ localGate L e p y=true := by
  by_cases h:(L.space.atoms p).any (fun y=>g p y && localGate L e p y)=true
  · obtain ⟨y,hy,hg⟩:=List.any_eq_true.mp h
    exact ⟨y,by simpa [Bool.and_eq_true] using hg⟩
  · have hh : (L.space.atoms p).any (fun y=>g p y && localGate L e p y)=false := by
      cases he':(L.space.atoms p).any (fun y=>g p y && localGate L e p y) <;> simp_all
    have hbad : lopConflict L S g e=true := by
      apply List.any_eq_true.mpr
      refine ⟨p,he,?_⟩
      rw [hh]
      simp [List.contains_iff_mem,hp]
    simp [hc] at hbad

/-- Exact laminar substitution: if a previously true event does not
conflict with the query, moving an outside coordinate into its query
cylinder cannot make the event false. -/
theorem lop_laminar_event_preserve (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool)
    (e p y : Nat) (x : Assignment) (hc : lopConflict L S g e=false)
    (hlam : ∀ r∈S,r∈L.support e→LaminarSets (g r) (localGate L e r))
    (hout : lopQueryGate S g p (x p)=false) (hin : lopQueryGate S g p y=true)
    (hevent : eventGate L e x=true) : eventGate L e (update x p y)=true := by
  have hp : p∈S := by
    by_cases h:p∈S
    · exact h
    · simp [lopQueryGate,List.contains_iff_mem,h] at hout
  have h0 : g p (x p)=false := by simpa [lopQueryGate,List.contains_iff_mem,hp] using hout
  have h1 : g p y=true := by simpa [lopQueryGate,List.contains_iff_mem,hp] using hin
  apply List.all_eq_true.mpr
  intro r hr
  by_cases h:r=p
  · subst r
    have hold := (List.all_eq_true.mp hevent) p hr
    have hnew : localGate L e p y=true := by
      rcases hlam p hp hr with hsub|hsup|hdis
      · exact hsub y h1
      · have hb:=hsup (x p) hold
        simp [h0] at hb
      · obtain ⟨a,ha,hb⟩:=lop_nonconflict_intersect L S g e p hp hr hc
        have hx:=hdis a ha
        simp [hb] at hx
    simpa [update] using hnew
  · simpa [update,h] using (List.all_eq_true.mp hevent) r hr

theorem lop_laminar_avoid_mono (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (F : List Nat)
    (hlam : LaminarQuery L S g F) (hc : ∀ e∈F,lopConflict L S g e=false)
    (p y : Nat) (x : Assignment)
    (hout : lopQueryGate S g p (x p)=false) (hin : lopQueryGate S g p y=true) :
    bInd (avoidGate L F (update x p y))≤bInd (avoidGate L F x) := by
  cases h:avoidGate L F (update x p y)
  · simp [bInd]
  · have hh : avoidGate L F x=true := by
      apply List.all_eq_true.mpr
      intro e he
      cases hev:eventGate L e x
      · rfl
      · have hpres:=lop_laminar_event_preserve L S g e p y x (hc e he) (hlam e he) hout hin hev
        have hav: (!eventGate L e (update x p y))=true := (List.all_eq_true.mp h) e he
        simp [hpres] at hav
    simp [h,hh]

/-- Product mass comparison for a literal laminar query conditioned on
avoidance of any nonconflicting family. Handles zero-mass queries. -/
theorem literal_laminar_lop (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (F : List Nat)
    (hlam : LaminarQuery L S g F) (hc : ∀ e∈F,lopConflict L S g e=false) :
    mass L.space (fun x=>lopRectInd (lopQueryGate S g) L.space.coords x*bInd (avoidGate L F x))*
      totalMass L.space L.space.coords≤
      mass L.space (lopRectInd (lopQueryGate S g) L.space.coords)*Zmass L F := by
  have h:=lop_rect_expect L.space (lopQueryGate S g) L.space.coords (fun x=>bInd (avoidGate L F x)) zeroAssignment
    L.coordsND (fun p _ x y ho hi=>lop_laminar_avoid_mono L S g F hlam hc p y x ho hi)
  rw [←lop_rect_mass_expect L.space (lopQueryGate S g) L.space.coords zeroAssignment L.coordsND] at h
  simpa [mass,Zmass,Nat.mul_comm] using h

/-- A Boolean rectangle over a sublist equals its full-coordinate product
indicator; coordinates outside the support have the universal gate. -/
theorem lopRectInd_bool (q : Nat→Nat→Bool) (ps : List Nat) (x : Assignment) :
    lopRectInd q ps x=bInd (ps.all (fun p=>q p (x p))) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change bInd (q p (x p))*lopRectInd q ps x=bInd (q p (x p) && ps.all (fun p=>q p (x p)))
    rw [ih]
    cases q p (x p) <;> cases ps.all (fun p=>q p (x p)) <;> rfl

theorem lop_query_support_eq (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) (x : Assignment)
    (hs : ∀ p∈S,p∈L.space.coords) : lopRectInd (lopQueryGate S g) L.space.coords x=bInd (S.all (fun p=>g p (x p))) := by
  rw [lopRectInd_bool]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h p hp
    simpa [lopQueryGate,List.contains_iff_mem,hp] using h p (hs p hp)
  · intro h p hp
    by_cases he:p∈S
    · simpa [lopQueryGate,List.contains_iff_mem,he] using h p he
    · simp [lopQueryGate,List.contains_iff_mem,he]

#print axioms lop_laminar_event_preserve
#print axioms literal_laminar_lop
end EP273.CliqueLLL

import SignedCompressedState

namespace EP273.SignedMemoVector
open EP273.SignedComputedRows EP273.SignedComputedRow EP273.SignedRawStateBound
open EP273.SignedRawLeaf EP273.SignedDirectState EP273.SignedStateProjection
open EP273.SignedFoldedGuard EP273.SignedFoldedVector EP273.SignedFoldedFast
open EP273.RootSmoothReflection EP273.WidePackedProjection EP273.WidePackedState EP273.Reduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Normalized packed-vector shape, independent of sign and scaling
factor. Many distinct CRT cylinders share exactly the same vector. -/
structure Shape where
  d : Nat
  g : Nat
  phase : Nat
  b : Nat
  rb : Nat
  deriving DecidableEq

def shapeOf (d:Nat) (c:Cylinder) : Shape :=
  ⟨d,c.m.gcd d,c.r%(c.m.gcd d),H.gcd c.m,c.r%(H.gcd c.m)⟩

def unitShape (packed:Nat) (s:Shape) : Nat :=
  let h:=H.gcd s.d
  let lanes:=(packed&&&packedBlock H s.b s.rb)%(B^h-1)
  (lanes*((B^s.d-1)/(B^h-1)))&&&((B-1)*packedBlock s.d s.g s.phase)

theorem termVector_unit (Q packed d:Nat) (t:STerm) :
    termVector Q packed d t =
      t.sign*Int.ofNat (unitShape packed (shapeOf d t.c)*
        (Q/(H.lcm (t.c.m.lcm d)))) := by
  rfl

/-- Each cache entry supplies the exact unsigned shape vector. The
cache is checked once per root, not once per row or signed term. -/
structure Entry where
  shape : Shape
  value : Nat

def entryOK (packed:Nat) (e:Entry) : Bool :=
  decide (e.value=unitShape packed e.shape)

structure Ref where
  index : Nat
  factor : Int

def refOK (Q d count:Nat) (table:Nat→Entry) (t:STerm) (r:Ref) : Bool :=
  decide (r.index<count ∧ (table r.index).shape=shapeOf d t.c ∧
    r.factor=t.sign*Int.ofNat (Q/(H.lcm (t.c.m.lcm d))))

def refsOK (Q d count:Nat) (table:Nat→Entry) : List STerm→List Ref→Bool
  | [],[]=>true
  | t::ts,r::rs=>refOK Q d count table t r && refsOK Q d count table ts rs
  | _,_=>false

def memoValue (table:Nat→Entry) (rs:List Ref) : Int :=
  (rs.map (fun r=>r.factor*Int.ofNat (table r.index).value)).sum

theorem memo_eq_group (Q packed d count:Nat) (table:Nat→Entry)
    (ts:List STerm) (rs:List Ref)
    (hc:∀i<count,entryOK packed (table i)=true)
    (h:refsOK Q d count table ts rs=true) :
    memoValue table rs=groupVector Q packed d ts := by
  induction ts generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs => simp [refsOK] at h
  | cons t ts ih =>
    cases rs with
    | nil => simp [refsOK] at h
    | cons r rs =>
      have hh := Bool.and_eq_true_iff.mp h
      have href : r.index<count ∧ (table r.index).shape=shapeOf d t.c ∧
        r.factor=t.sign*Int.ofNat (Q/(H.lcm (t.c.m.lcm d))) :=
          of_decide_eq_true hh.1
      have he : (table r.index).value=unitShape packed (table r.index).shape :=
        of_decide_eq_true (hc r.index href.1)
      unfold memoValue groupVector at *
      simp only [List.map_cons,List.sum_cons]
      rw [ih rs hh.2,href.2.2,he,href.2.1,termVector_unit]
      have hm : Int.ofNat (unitShape packed (shapeOf d t.c)*(Q/(H.lcm (t.c.m.lcm d)))) =
          Int.ofNat (unitShape packed (shapeOf d t.c))*Int.ofNat (Q/(H.lcm (t.c.m.lcm d))) := rfl
      rw [hm]
      congr 1
      ac_rfl

structure MemoRow where
  spec : RowSpec
  refs : List Ref

def memoRowValue (table:Nat→Entry) (r:MemoRow) : EP273.SignedDirectState.Row :=
  ⟨r.spec.d,(memoValue table r.refs).toNat,r.spec.top,r.spec.second,r.spec.rep⟩

def memoRowOK (Q packed count:Nat) (table:Nat→Entry) (ts:List STerm) (r:MemoRow) : Bool :=
  refsOK Q r.spec.d count table ts r.refs &&
  shapeOK Q r.spec.d ts &&
  upperOK Q r.spec.d (memoValue table r.refs).toNat r.spec.top r.spec.second r.spec.rep

theorem memo_row_sound (Q mask packed count:Nat) (table:Nat→Entry)
    (ts:List STerm) (r:MemoRow) (as:List Cylinder) (qss:List (List (Option Cylinder)))
    (hc:∀i<count,entryOK packed (table i)=true)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts)
    (h:memoRowOK Q packed count table ts r=true) :
    rowOK Q packed ts (memoRowValue table r)=true := by
  simp only [memoRowOK,Bool.and_eq_true] at h
  have he:=memo_eq_group Q packed r.spec.d count table ts r.refs hc h.1.1
  have hcomputed:computedOK Q packed r.spec.d ts r.spec.top r.spec.second r.spec.rep=true := by
    unfold computedOK
    rw [←he]
    exact Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2⟩
  have hv:memoRowValue table r = computedRow Q packed r.spec.d ts r.spec.top r.spec.second r.spec.rep := by
    unfold memoRowValue computedRow
    rw [he]
  rw [hv]
  exact computed_row_checked Q mask packed r.spec.d ts r.spec.top r.spec.second r.spec.rep hp as qss hr hcomputed

theorem memo_rows_sound (Q mask packed count:Nat) (table:Nat→Entry)
    (ts:List STerm) (rs:List MemoRow) (as:List Cylinder) (qss:List (List (Option Cylinder)))
    (hc:∀i<count,entryOK packed (table i)=true)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts)
    (h:rs.all (memoRowOK Q packed count table ts)=true) :
    (rs.map (memoRowValue table)).all (rowOK Q packed ts)=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨r,hrw,rfl⟩:=List.mem_map.mp hw
  exact memo_row_sound Q mask packed count table ts r as qss hc hp hr
    (List.all_eq_true.mp h r hrw)


/-- Implicit references avoid storing an index for every (row,term).
Any lookup implementation is safe because refsOK checks the returned
entry against the actual normalized shape and exact factor. -/
def implicitRefs (Q d:Nat) (lookup:Shape→Nat) (ts:List STerm) : List Ref :=
  ts.map (fun t=>⟨lookup (shapeOf d t.c),
    t.sign*Int.ofNat (Q/(H.lcm (t.c.m.lcm d)))⟩)

def implicitRow (Q:Nat) (lookup:Shape→Nat) (ts:List STerm) (r:RowSpec) : MemoRow :=
  ⟨r,implicitRefs Q r.d lookup ts⟩

def implicitRows (Q:Nat) (lookup:Shape→Nat) (ts:List STerm) (rs:List RowSpec) : List MemoRow :=
  rs.map (implicitRow Q lookup ts)

/-- Fully explicit deterministic key, used only to speed lookup;
no injectivity assumption enters soundness. Wrong lookup keys fail the
shape verification in refsOK. -/
def shapeKey (s:Shape) : Nat :=
  ((((s.d*1048576+s.g)*1048576+s.phase)*1048576+s.b)*1048576+s.rb)

def lookupLoop (entries:Array Entry) (key:Nat) : Nat→Nat→Nat→Nat
  | 0,_,_=>entries.size
  | fuel+1,lo,hi=>
    if lo<hi then
      let mid:=(lo+hi)/2
      let e:=entries.getD mid ⟨⟨0,0,0,0,0⟩,0⟩
      let k:=shapeKey e.shape
      if k=key then mid
      else if k<key then lookupLoop entries key fuel (mid+1) hi
      else lookupLoop entries key fuel lo mid
    else entries.size

def lookupShape (entries:Array Entry) (s:Shape) : Nat :=
  lookupLoop entries (shapeKey s) (Nat.log2 (entries.size+1)+2) 0 entries.size

def arrayEntry (entries:Array Entry) (i:Nat) : Entry :=
  entries.getD i ⟨⟨0,0,0,0,0⟩,0⟩

def tableOK (packed:Nat) (entries:Array Entry) : Bool :=
  (List.range entries.size).all (fun i=>entryOK packed (arrayEntry entries i))

theorem table_sound (packed:Nat) (entries:Array Entry)
    (hc:tableOK packed entries=true) :
    ∀i<entries.size,entryOK packed (arrayEntry entries i)=true := by
  intro i hi
  exact List.all_eq_true.mp hc i (List.mem_range.mpr hi)

def cachedRows (Q:Nat) (entries:Array Entry) (ts:List STerm) (rs:List RowSpec) :
    List EP273.SignedDirectState.Row :=
  (implicitRows Q (lookupShape entries) ts rs).map (memoRowValue (arrayEntry entries))

def cachedRowsOK (Q packed:Nat) (entries:Array Entry) (ts:List STerm) (rs:List RowSpec) : Bool :=
  (implicitRows Q (lookupShape entries) ts rs).all
    (memoRowOK Q packed entries.size (arrayEntry entries) ts)

theorem cached_rows_sound (Q mask packed:Nat) (entries:Array Entry)
    (ts:List STerm) (rs:List RowSpec) (as:List Cylinder) (qss:List (List (Option Cylinder)))
    (hc:tableOK packed entries=true)
    (hp:encode H mask=packed) (hr:replay as qss initial=some ts)
    (h:cachedRowsOK Q packed entries ts rs=true) :
    (cachedRows Q entries ts rs).all (rowOK Q packed ts)=true :=
  memo_rows_sound Q mask packed entries.size (arrayEntry entries) ts
    (implicitRows Q (lookupShape entries) ts rs) as qss
    (table_sound packed entries hc) hp hr h

end EP273.SignedMemoVector
#print axioms EP273.SignedMemoVector.termVector_unit
#print axioms EP273.SignedMemoVector.memo_eq_group
#print axioms EP273.SignedMemoVector.memo_rows_sound

#print axioms EP273.SignedMemoVector.cached_rows_sound

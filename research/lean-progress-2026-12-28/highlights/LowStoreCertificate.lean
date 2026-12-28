import GridStoreCertificate
import LowTableChecker
import SourceGridIndex
namespace EP273.LowStoreCertificate
open EP273.GridArrayCertificate EP273.GridStoreCertificate EP273.LowTableChecker EP273.LowCellCertificate EP273.LowConcrete EP273.SourceGridIndex EP273.FiniteLowArithmetic EP273.LowGridFactor EP273.LowPrefixArithmetic EP273.AxisCumulative
set_option autoImplicit false
set_option maxHeartbeats 2000000
structure LowStore where
  grid : Store
  pred : Nat→Nat→Nat
  value : Nat→Nat→Nat

def baseOK (p pidx : Nat) (s : LowStore) (i : Nat) (r : Row) : Bool :=
    if expAt r.es pidx=0 then decide (s.value 0 i=fastBase r.n p)
    else decide (s.value 0 i=0)

def stageOK (pidx : Nat) (s : LowStore) (i : Nat) (r : Row) (a : Nat) : Bool :=
    if a=pidx then decide (s.value (a+1) i=s.value a i)
    else match predAxis a r.es with
      | none => decide (s.value (a+1) i=s.value a i)
      | some ds =>
        let j := s.pred i a
        decide (j<s.grid.size) &&
        (match s.grid.get j with
          | none => false
          | some t => decide (t.es=ds ∧ s.value (a+1) i=s.value (a+1) j+s.value a i))

def localLowOK (p pidx : Nat) (ps : List Nat) (s : LowStore) (i : Nat) : Bool :=
  if i<s.grid.size then
    match s.grid.get i with
    | none => false
    | some r => baseOK p pidx s i r && (List.range ps.length).all (stageOK pidx s i r)
  else true

def lowBlockOK (p pidx : Nat) (ps : List Nat) (W : Nat) (s : LowStore) (b : Nat) : Bool :=
    (List.range W).all fun j => localLowOK p pidx ps s (b*W+j)

theorem lowBlocks_cover (p pidx : Nat) (ps : List Nat) (W : Nat) (s : LowStore) (hw : 0<W)
    (h : ∀ b<ceilDiv s.grid.size W,lowBlockOK p pidx ps W s b=true) :
    ∀ i<s.grid.size,localLowOK p pidx ps s i=true := by
  intro i hi
  have hceil := ceil_upper s.grid.size W hw
  have hb : i/W<ceilDiv s.grid.size W := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr; rw [Nat.mul_comm]; omega
  have hj : i%W<W := Nat.mod_lt i hw
  have h0 := List.all_eq_true.mp (h (i/W) hb) (i%W) (List.mem_range.mpr hj)
  have he : i/W*W+i%W=i := by rw [Nat.mul_comm,Nat.div_add_mod]
  simpa [he] using h0

theorem localLowOK_row (p pidx : Nat) (ps : List Nat) (s : LowStore) (i : Nat) (r : Row)
    (hi : i<s.grid.size) (hr : s.grid.get i=some r) (h : localLowOK p pidx ps s i=true) :
    baseOK p pidx s i r=true ∧
      ∀ a<ps.length,stageOK pidx s i r a=true := by
  simp only [localLowOK,hi,if_true,hr,Bool.and_eq_true_iff] at h
  exact ⟨h.1,fun a ha => List.all_eq_true.mp h.2 a (List.mem_range.mpr ha)⟩

def HasEs (s : Store) (es : List Nat) : Prop :=
    ∃ i<s.size,∃ r : Row,s.get i=some r ∧ r.es=es

theorem rowIndex_unique (ps : List Nat) (B R : Nat) (s : Store)
    (h : ∀ i<s.size,localOK ps B R s i=true)
    (i j : Nat) (ri rj : Row) (hi : i<s.size) (hj : j<s.size)
    (hri : s.get i=some ri) (hrj : s.get j=some rj) (he : ri.es=rj.es) :
    i=j := by
  have hr1 : ri.es.length=ps.length ∧ ri.n=nprod ps ri.es ∧ ri.n≤B ∧
      ri.t=EP273.SupportMoment.tau ri.es ∧ ri.mask=mask6 ri.es ∧ ri.b24=bin24 ri.es ∧
      ri.b48=bin48 ri.es ∧ ri.w=R/ri.n ∧ ri.succs.length=ps.length :=
      of_decide_eq_true (localOK_row ps B R s i ri hi hri (h i hi)).1
  have hr2 : rj.es.length=ps.length ∧ rj.n=nprod ps rj.es ∧ rj.n≤B ∧
      rj.t=EP273.SupportMoment.tau rj.es ∧ rj.mask=mask6 rj.es ∧ rj.b24=bin24 rj.es ∧
      rj.b48=bin48 rj.es ∧ rj.w=R/rj.n ∧ rj.succs.length=ps.length :=
      of_decide_eq_true (localOK_row ps B R s j rj hj hrj (h j hj)).1
  have hn : ri.n=rj.n := by rw [hr1.2.1,he,←hr2.2.1]
  have hni : EP273.GridStoreCertificate.nAt s i=ri.n := by simp [EP273.GridStoreCertificate.nAt,hri]
  have hnj : EP273.GridStoreCertificate.nAt s j=rj.n := by simp [EP273.GridStoreCertificate.nAt,hrj]
  by_cases hij : i<j
  · have hh := allLocal_strict ps B R s h i j hij hj
    omega
  · by_cases hji : j<i
    · have hh := allLocal_strict ps B R s h j i hji hi
      omega
    · omega

noncomputable def chosenIndex (s : Store) (es : List Nat) : Nat := by
  classical
  exact if h : HasEs s es then Classical.choose h else 0
noncomputable def abstractTable (s : LowStore) (a : Nat) (es : List Nat) : Nat :=
    s.value a (chosenIndex s.grid es)

theorem chosenIndex_eq (ps : List Nat) (B R : Nat) (s : Store)
    (h : ∀ i<s.size,localOK ps B R s i=true) (es : List Nat) (i : Nat) (r : Row)
    (hi : i<s.size) (hr : s.get i=some r) (he : r.es=es) :
    chosenIndex s es=i := by
  have hh : HasEs s es := ⟨i,hi,r,hr,he⟩
  classical
  unfold chosenIndex
  rw [dif_pos hh]
  obtain ⟨hj,t,ht,hte⟩ := Classical.choose_spec hh
  exact rowIndex_unique ps B R s h _ i t r hj hi ht hr (hte.trans he.symm)

theorem abstractTable_at (ps : List Nat) (B R : Nat) (s : LowStore)
    (h : ∀ i<s.grid.size,localOK ps B R s.grid i=true)
    (a i : Nat) (r : Row) (hi : i<s.grid.size) (hr : s.grid.get i=some r) :
    abstractTable s a r.es=s.value a i := by
  unfold abstractTable
  rw [chosenIndex_eq ps B R s.grid h r.es i r hi hr rfl]

theorem vecLe_expAt (es fs : List Nat) (i : Nat) (h : vecLe es fs) :
    expAt es i≤expAt fs i := by
  induction es generalizing fs i with
  | nil => cases fs with
    | nil => exact Nat.le_refl 0
    | cons f fs => cases h
  | cons e es ih =>
    cases fs with
    | nil => cases h
    | cons f fs =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih fs i h.2

theorem predAxis_zero (i : Nat) (es : List Nat) (h : expAt es i=0) :
    predAxis i es=none := by
  induction i generalizing es with
  | zero =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases e with
      | zero => rfl
      | succ e => cases h
  | succ i ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [predAxis,ih es h]

theorem stage_at_sound (ps : List Nat) (B R : Nat) (s : LowStore)
    (hg : ∀ i<s.grid.size,localOK ps B R s.grid i=true)
    (pidx a i : Nat) (r : Row) (hi : i<s.grid.size) (hr : s.grid.get i=some r)
    (hz : expAt r.es pidx=0) (hs : stageOK pidx s i r a=true) :
    axisRec a (abstractTable s a) (abstractTable s (a+1)) r.es := by
  apply (checkAxisRow_iff a _ _ r.es).mp
  unfold checkAxisRow
  by_cases ha : a=pidx
  · subst a
    rw [predAxis_zero pidx r.es hz,abstractTable_at ps B R s hg _ i r hi hr,
      abstractTable_at ps B R s hg _ i r hi hr]
    simpa [stageOK] using hs
  · simp only [stageOK,ha,if_false] at hs
    cases hd : predAxis a r.es with
    | none =>
      rw [abstractTable_at ps B R s hg _ i r hi hr,abstractTable_at ps B R s hg _ i r hi hr]
      simpa only [hd] using hs
    | some ds =>
      simp only [hd,Bool.and_eq_true_iff] at hs
      have hj : s.pred i a<s.grid.size := of_decide_eq_true hs.1
      cases ht : s.grid.get (s.pred i a) with
      | none => simp only [ht,Bool.false_eq_true] at hs; exact False.elim hs.2
      | some t =>
        have hht : t.es=ds ∧ s.value (a+1) i=s.value (a+1) (s.pred i a)+s.value a i :=
          of_decide_eq_true (by simpa only [ht] using hs.2)
        change decide (abstractTable s (a+1) r.es=abstractTable s (a+1) ds+abstractTable s a r.es)=true
        apply decide_eq_true
        rw [←hht.1,abstractTable_at ps B R s hg _ i r hi hr,
          abstractTable_at ps B R s hg _ i r hi hr,
          abstractTable_at ps B R s hg _ (s.pred i a) t hj ht]
        exact hht.2

theorem store_low_sound (ps : List Nat) (B R W : Nat) (s : LowStore)
    (p pidx : Nat) (hp : 11≤p) (hp2 : p≤29) (hw : 0<W)
    (hgrid : ∀ b<ceilDiv s.grid.size W,blockOK ps B R W s.grid b=true)
    (hlow : ∀ b<ceilDiv s.grid.size W,lowBlockOK p pidx ps W s b=true)
    (h1 : hasN s.grid 1) (hps : ∀ p∈ps,EP273.FinitePrimality.prime p) (hnd : ps.Nodup)
    (i : Nat) (r : Row) (hi : i<s.grid.size) (hr : s.grid.get i=some r)
    (hz : expAt r.es pidx=0) :
    s.value ps.length i=lowCell ps r.es p := by
  have hg := blocks_cover ps B R W s.grid hw hgrid
  have hl := lowBlocks_cover p pidx ps W s hw hlow
  have hrow : r.es.length=ps.length ∧ r.n=nprod ps r.es ∧ r.n≤B ∧
      r.t=EP273.SupportMoment.tau r.es ∧ r.mask=mask6 r.es ∧ r.b24=bin24 r.es ∧
      r.b48=bin48 r.es ∧ r.w=R/r.n ∧ r.succs.length=ps.length :=
      of_decide_eq_true (localOK_row ps B R s.grid i r hi hr (hg i hi)).1
  have hp0 : ∀ p∈ps,0<p := fun p hm => by have hh := (hps p hm).1; omega
  have existsRow : ∀ ds, vecLe ds r.es → ∃ j<s.grid.size,∃ t : Row,s.grid.get j=some t ∧ t.es=ds := by
    intro ds hd
    have hlen := vecLe_length ds r.es hd
    have hle := Nat.le_of_dvd (nprod_pos ps r.es hp0) (nprod_dvd ps ds r.es hd)
    have hb : nprod ps ds≤B := by rw [←hrow.2.1] at hle; omega
    exact store_exponent_complete ps B R W s.grid hw hgrid h1 hps hnd ds (by omega) hb
  have hbase : ∀ ds,vecLe ds r.es → abstractTable s 0 ds=sourceBase (nprod ps ds) p := by
    intro ds hd
    obtain ⟨j,hj,t,ht,he⟩ := existsRow ds hd
    have hz0 : expAt t.es pidx=0 := by rw [he]; have hh := vecLe_expAt ds r.es pidx hd; omega
    have hb := (localLowOK_row p pidx ps s j t hj ht (hl j hj)).1
    have hbt : s.value 0 j=fastBase t.n p := of_decide_eq_true (by simpa [baseOK,hz0] using hb)
    have hrow2 : t.es.length=ps.length ∧ t.n=nprod ps t.es ∧ t.n≤B ∧
      t.t=EP273.SupportMoment.tau t.es ∧ t.mask=mask6 t.es ∧ t.b24=bin24 t.es ∧
      t.b48=bin48 t.es ∧ t.w=R/t.n ∧ t.succs.length=ps.length :=
      of_decide_eq_true (localOK_row ps B R s.grid j t hj ht (hg j hj)).1
    rw [←he,abstractTable_at ps B R s hg _ j t hj ht,hbt,hrow2.2.1]
    exact fastBase_eq (nprod ps t.es) p (nprod_pos ps t.es hp0) hp hp2
  have hstage : ∀ a<r.es.length,∀ ds,vecLe ds r.es → axisRec a (abstractTable s a) (abstractTable s (a+1)) ds := by
    intro a ha ds hd
    obtain ⟨j,hj,t,ht,he⟩ := existsRow ds hd
    have hz0 : expAt t.es pidx=0 := by rw [he]; have hh := vecLe_expAt ds r.es pidx hd; omega
    have hs := (localLowOK_row p pidx ps s j t hj ht (hl j hj)).2 a (by omega)
    rw [←he]
    exact stage_at_sound ps B R s hg pidx a j t hj ht hz0 hs
  have h0 := cell_table_sound ps r.es p (abstractTable s) hbase hstage
  rw [hrow.1,abstractTable_at ps B R s hg _ i r hi hr] at h0
  exact h0

#print axioms store_low_sound
#print axioms lowBlocks_cover
#print axioms stage_at_sound
end EP273.LowStoreCertificate

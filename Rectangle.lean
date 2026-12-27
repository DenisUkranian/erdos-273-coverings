import Slices
/-! A rectangle of allowed residues at any number of distinct primes.
All counts use the original period. A label pays an extra factor
only in the coordinates which divide its modulus. -/
namespace EP273.Rotation
open Distortion Marriage
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Rule where
  q : Nat
  allow : Nat → Bool

def width (t : Rule) := ((List.range t.q).filter t.allow).length
def test (ts : List Rule) : Nat → Bool := fun x => ts.all fun t => t.allow (x%t.q)
def widthAll (ts : List Rule) := (ts.map width).foldr Nat.mul 1
def factorAt (t : Rule) (m : Nat) := if t.q ∣ m then t.q else width t
def factors (ts : List Rule) (m : Nat) := (ts.map (fun t => factorAt t m)).foldr Nat.mul 1
def volume (ts : List Rule) := (ts.map Rule.q).foldr Nat.mul 1

def sound (L : Nat) (ts : List Rule) :=
  (ts.map Rule.q).Nodup ∧ ∀ t ∈ ts, prime t.q ∧ t.q ∣ L

theorem restrictStep (xs : List Nat) (L : Nat) (t : Rule) (ts : List Rule)
    (sub : xs ⊆ List.range L) (nd : xs.Nodup) (ok : sound L (t::ts))
    (c : Nat) (hc : ¬t.q ∣ c) (orbit : ∀ x ∈ xs, ∀ j, (x+c*j)%L ∈ xs) :
    (xs.filter (test (t::ts))).length * t.q =
      width t * (xs.filter (test ts)).length := by
  have nt : t.q ∉ ts.map Rule.q := (List.nodup_cons.mp ok.1).1
  obtain ⟨hp,d⟩ := ok.2 t (by simp)
  obtain ⟨b,hb,h⟩ := multiple hp (ts.map Rule.q) (by
    intro p h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    intro bad
    have e := (ok.2 u (by simp [hu])).1.2 t.q hp.1 bad
    exact nt (List.mem_map.mpr ⟨u,hu,e.symm⟩))
  have db (u : Rule) (hu : u ∈ ts) := h u.q (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have z := exactSlices (xs.filter (test ts)) t.q L (c*b) t.allow hp d (avoidMul hp hc hb)
    (fun _ hx => sub (List.mem_filter.mp hx).1) (nd.sublist List.filter_sublist) (by
      intro x hx j
      obtain ⟨hx,g⟩ := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨by rw [Nat.mul_assoc]; exact orbit x hx (b*j), List.all_eq_true.mpr ?_⟩
      intro u hu
      rw [Nat.mod_mod_of_dvd _ (ok.2 u (by simp [hu])).2,stay (Nat.dvd_trans (db u hu) (Nat.dvd_mul_left _ c))]
      exact List.all_eq_true.mp g u hu)
  have e : xs.filter (test (t::ts)) = part (xs.filter (test ts)) t.q t.allow := by
    rw [part,List.filter_filter]
    apply congrArg (fun p => xs.filter p)
    funext x
    simp only [test,List.all_cons,Bool.and_comm]
  rw [e]
  exact z

theorem onSmooth (a : RS) (s : List Nat) (L : Nat) (ts : List Rule) (lp : 0<L)
    (div : ∀ m ∈ s, m ∣ L) (ok : sound L ts) (av : ∀ t ∈ ts, ∀ m ∈ s, ¬t.q ∣ m) :
    ((roots a s L).filter (test ts)).length * volume ts = widthAll ts * missed a s L := by
  induction ts with
  | nil => simp [test,volume,widthAll,missed,roots]
  | cons t ts ih =>
    let xs := roots a s L
    obtain ⟨c,hc,dc⟩ := multiple (ok.2 t (by simp)).1 s (av t (by simp))
    have z := restrictStep xs L t ts List.filter_sublist.subset
      (List.nodup_range.sublist List.filter_sublist) ok c hc (by
        intro x hx j
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ lp),List.all_eq_true.mpr ?_⟩
        intro m hm
        simp only [Nat.mod_mod_of_dvd _ (div m hm),stay (dc m hm)]
        exact List.all_eq_true.mp (List.mem_filter.mp hx).2 m hm)
    have h := ih ⟨(List.nodup_cons.mp ok.1).2,fun u hu => ok.2 u (by simp [hu])⟩
      (fun u hu => av u (by simp [hu]))
    change (xs.filter (test (t::ts))).length * (t.q * volume ts) = width t * widthAll ts * missed a s L
    rw [←Nat.mul_assoc, z, Nat.mul_assoc]
    rw [h,Nat.mul_assoc]


def block (m r L : Nat) := (List.range L).filter fun x => decide (x%m=r)

theorem onBlock (m r L : Nat) (ts : List Rule) (lp : 0<L)
    (dm : m ∣ L) (ok : sound L ts) :
    ((block m r L).filter (test ts)).length * volume ts ≤ factors ts m * fee L m := by
  let xs := block m r L
  induction ts with
  | nil =>
    let a := fun _ : Nat => r
    have v := unionFee a [m] xs L (List.nodup_range.sublist List.filter_sublist)
      (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
      (by simpa using Nat.pos_of_dvd_of_pos dm lp) (by simpa using dm) (by
        intro x h
        exact ⟨m,by simp,by
          change x%m = r%m
          conv => rhs; rw [←of_decide_eq_true (List.mem_filter.mp h).2,Nat.mod_mod]⟩)
    refine Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) ?_
    simpa [wt,xs,volume,factors] using v
  | cons t ts ih =>
    have h := ih ⟨(List.nodup_cons.mp ok.1).2,fun u hu => ok.2 u (by simp [hu])⟩
    have k : (xs.filter (test (t::ts))).length * t.q ≤ factorAt t m * (xs.filter (test ts)).length := by
      by_cases d : t.q ∣ m
      · rw [factorAt,if_pos d,Nat.mul_comm t.q]
        apply Nat.mul_le_mul_right
        apply lenSub _ _ ((List.nodup_range.sublist (show xs.Sublist (List.range L) from
          List.filter_sublist)).sublist List.filter_sublist)
        intro x hx
        obtain ⟨mem,hh⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr fun u hu =>
          List.all_eq_true.mp hh u (List.mem_cons_of_mem _ hu)⟩
      · rw [factorAt,if_neg d]
        apply Nat.le_of_eq
        apply restrictStep xs L t ts List.filter_sublist.subset
          (List.nodup_range.sublist List.filter_sublist) ok m d
        intro x hx j
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ lp),?_⟩
        rw [Nat.mod_mod_of_dvd _ dm,stay (Nat.dvd_refl _)]
        exact (List.mem_filter.mp hx).2
    change (xs.filter (test (t::ts))).length * (t.q * volume ts) ≤
      factorAt t m * factors ts m * fee L m
    rw [←Nat.mul_assoc,Nat.mul_assoc (factorAt t m)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ k) ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h

end EP273.Rotation

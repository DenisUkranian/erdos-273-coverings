import TwoPrimes
/-! A prime can be restricted to any subset of its residues.
The only invariance needed is closure under a single rotation. -/
namespace EP273.Rotation
open Distortion Marriage
set_option autoImplicit false
set_option maxHeartbeats 3500000

def part (l : List Nat) (q : Nat) (p : Nat → Bool) := l.filter fun x => p (x%q)

theorem cutSum (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases z : p a <;> simp only [List.filter_cons,z,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

theorem oneSlice (xs : List Nat) (q L r b : Nat)
    (hp : prime q) (d : q ∣ L) (hb : ¬q ∣ b)
    (subx : xs ⊆ List.range L) (nx : xs.Nodup)
    (closed : ∀ x ∈ xs, ∀ i, (x+b*i)%L ∈ xs) :
    (xs.filter (fun x => decide (x%q=r))).length * q ≤ xs.length := by
  let v := xs.filter (fun x => decide (x%q=r))
  let l := box v (List.range q)
  let f : Nat × Nat → Nat := fun p => (p.1+b*p.2)%L
  have tag (x i : Nat) (h : x ∈ v) : f (x,i)%q=(r+b*i)%q := by
    have u : x%q=r := of_decide_eq_true (List.mem_filter.mp h).2
    simp only [f,Nat.mod_mod_of_dvd _ d]
    rw [←u]
    conv => lhs; rw [Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
  have inj : ∀ p ∈ l, ∀ z ∈ l, f p=f z → p=z := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨vx,hi⟩ := inBox.mp hx
    obtain ⟨vy,hj⟩ := inBox.mp hy
    have h := congrArg (fun n => n%q) eq
    dsimp only at h
    rw [tag x i vx,tag y j vy] at h
    have e := Nat.le_antisymm (indexLe hp hb (List.mem_range.mp hi) _ h)
      (indexLe hp hb (List.mem_range.mp hj) _ h.symm)
    subst j
    have sm (t : Nat) (ht : t ∈ v) := List.mem_range.mp
      (subx (List.mem_filter.mp ht).1)
    exact Prod.ext (cancelShift (k:=b*i) (sm _ vx) (sm _ vy) eq) rfl
  have sub : ∀ x ∈ l.map f, x ∈ xs := by
    intro z hz
    obtain ⟨⟨x,i⟩,h,rfl⟩ := List.mem_map.mp hz
    exact closed _ (List.mem_filter.mp (inBox.mp h).1).1 i
  have nd : v.Nodup := nx.sublist List.filter_sublist
  have le := lenSub _ _ (ndMap f (ndBox nd List.nodup_range) inj) sub
  rw [List.length_map,lenBox,List.length_range] at le
  exact le

theorem someSlices (xs : List Nat) (q L b : Nat) (p : Nat → Bool)
    (hp : prime q) (d : q ∣ L) (hb : ¬q ∣ b)
    (subx : xs ⊆ List.range L) (nx : xs.Nodup)
    (closed : ∀ x ∈ xs, ∀ i, (x+b*i)%L ∈ xs) :
    (part xs q p).length * q ≤ ((List.range q).filter p).length * xs.length := by
  let t := (List.range q).filter p
  let w := fun x r : Nat => if x%q=r then 1 else 0
  have z : wt (part xs q p) (fun _ => 1) ≤ wt xs (fun x => wt t (w x)) := by
    refine Nat.le_trans ?_ (wtSub _ (part xs q p) xs (nx.sublist List.filter_sublist) List.filter_sublist.subset)
    apply wtMono
    intro x hx
    have u : x%q ∈ t := List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.mod_lt _ (by have := hp.1; omega)),(List.mem_filter.mp hx).2⟩
    simpa [w] using wtSingle t (w x) (x%q) u
  rw [sumConstant _ 1 (fun _ _ => rfl),Nat.mul_one,wtSwap] at z
  apply Nat.le_trans (Nat.mul_le_mul_right q z)
  rw [wtTimes,←sumConstant (s:=t) (fun _ => xs.length) _ (fun _ _ => rfl)]
  apply wtMono
  intro r _
  have k := wtIndicator xs (fun x => decide (x%q=r)) (fun _ => 1)
  rw [sumConstant _ 1 (fun _ _ => rfl),Nat.mul_one] at k
  simp only [decide_eq_true_eq] at k
  unfold w
  rw [k]
  exact oneSlice xs q L r b hp d hb subx nx closed

theorem exactSlices (xs : List Nat) (q L b : Nat) (p : Nat → Bool)
    (hp : prime q) (d : q ∣ L) (hb : ¬q ∣ b)
    (subx : xs ⊆ List.range L) (nx : xs.Nodup)
    (closed : ∀ x ∈ xs, ∀ i, (x+b*i)%L ∈ xs) :
    (part xs q p).length * q = ((List.range q).filter p).length * xs.length := by
  have a := someSlices xs q L b p hp d hb subx nx closed
  have c := someSlices xs q L b (fun x => !p x) hp d hb subx nx closed
  have z := Nat.mul_le_mul_right q (Nat.le_of_eq (cutSum xs fun x => p (x%q)).symm)
  have v := Nat.mul_le_mul_right xs.length (Nat.le_of_eq (cutSum (List.range q) p))
  rw [List.length_range,Nat.add_mul,Nat.mul_comm q] at v
  rw [Nat.add_mul] at z
  unfold part at *
  dsimp only at c
  omega

end EP273.Rotation

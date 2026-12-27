import Tail
/-! Exact exclusion certificates for an arbitrary single extra prime. -/
namespace EP273.Rotation
set_option autoImplicit false
set_option maxHeartbeats 3000000

def layer (q m : Nat) := ∃ e n, smooth n ∧ m=q*(q^e*n)

theorem fit (q : Nat) (l : List Nat) (h : ∀ m ∈ l, layer q m) :
    ∃ j, ∀ k, j ≤ k → ∀ m ∈ l, m ∈ (spread q (rect7 k) k).map (fun n => q*n) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons m l ih =>
    obtain ⟨e,n,sm,eq⟩ := h m (by simp)
    obtain ⟨i,u⟩ := fitAll [n] (by simpa)
    obtain ⟨j,v⟩ := ih (fun t ht => h t (by simp [ht]))
    refine ⟨i+j+e,?_⟩
    intro k hk x hx
    rcases List.mem_cons.mp hx with rfl|w
    · exact List.mem_map.mpr ⟨q^e*n,spreadMem (by omega) (u k (by omega) n (by simp)),eq.symm⟩
    · exact v k (by omega) x w

theorem price (q L : Nat) (hq : 1 < q) (l : List Nat) (nd : l.Nodup)
    (good : ∀ m ∈ l, layer q m) : 16*(q-1)*wt l (fee L) ≤ 35*L := by
  obtain ⟨k,sub⟩ := fit q l good
  let s := spread q (rect7 k) k
  have h := wtSub (fee L) _ _ nd (sub k (Nat.le_refl _))
  have b := Nat.le_trans (Nat.mul_le_mul_left q h) (scaleWt L q s)
  have g := geometric L q (rect7 k) k
  have z : (q-1)*wt l (fee L) ≤ wt (rect7 k) (fee L) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left (q-1) b)
    rw [Nat.sub_mul,Nat.one_mul]
    unfold s
    omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (euler L k)

structure Entry where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  witness : Nat

def value (q : Nat) (r : Entry) := q * (q^r.e * form r.a r.b r.c r.d)
def valid (q : Nat) (cheap : List Nat) (lo : Nat) (r : Entry) : Bool :=
  let m := value q r
  decide (lo<m) && (cheap.contains m ||
    (decide (1<r.witness) && decide (r.witness<m+1) && decide ((m+1)%r.witness=0)))

def check (q : Nat) (cheap : List Nat) : Nat → List Entry → Bool
  | _, [] => true
  | lo, r::t => valid q cheap lo r && check q cheap (value q r) t

theorem checked (q : Nat) (cheap : List Nat) (c : List Entry) (lo : Nat)
    (ok : check q cheap lo c = true) :
    (c.map (value q)).Nodup ∧ ∀ m ∈ c.map (value q),
      lo < m ∧ layer q m ∧ (m ∈ cheap ∨ ¬eligible m) := by
  induction c generalizing lo with
  | nil => simp
  | cons r c ih =>
    rw [check,Bool.and_eq_true] at ok
    obtain ⟨nd,prop⟩ := ih _ ok.2
    have w := ok.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
      List.contains_iff_mem] at w
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨fun h => (Nat.lt_irrefl _) (prop _ h).1,nd⟩,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · refine ⟨w.1,⟨r.e,_,⟨r.a,r.b,r.c,r.d,rfl⟩,rfl⟩,?_⟩
      rcases w.2 with u|⟨⟨p,z⟩,v⟩
      · exact .inl u
      exact .inr fun he => Nat.ne_of_lt z (he.2.2 _ p (Nat.dvd_of_mod_eq_zero v))
    · have d := prop _ h
      exact ⟨Nat.lt_trans w.1 d.1,d.2⟩

theorem remaining (q b : Nat) (hq : 1 < q) (l cheap : List Nat)
    (nd : l.Nodup) (good : ∀ m ∈ l, layer q m ∧ eligible m ∧ m ∉ cheap)
    (c : List Entry) (ok : check q cheap 0 c = true) :
    16*(q-1)*(wt l (fee (b*10000000)) + b * wt (c.map (value q)) (fee 10000000))
      ≤ 35*(b*10000000) := by
  obtain ⟨uniq,prop⟩ := checked q cheap c 0 ok
  have all : (l ++ c.map (value q)).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nd,uniq,?_⟩
    intro x hx y hy e
    subst y
    exact (prop _ hy).2.2.elim (good x hx).2.2 (fun k => k (good x hx).2.1)
  have z := price q (b*10000000) hq _ all (fun m hm => by
    rcases List.mem_append.mp hm with h|h
    · exact (good m h).1
    · exact (prop m h).2.1)
  rw [wtApp] at z
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (EP273.scale _ b 10000000) _)) z

end EP273.Rotation

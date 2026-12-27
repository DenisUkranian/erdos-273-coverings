import Table
namespace EP273
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 1 < d → d ∣ p → d=p
def eligible (m : Nat) := 4 ≤ m ∧ prime (m+1)
def outside (m : Nat) := eligible m ∧ m ∉ headMods

def witnessOK (m d : Nat) :=
  decide (m<4) || headMods.contains m ||
    (decide (1<d) && decide (d<m+1) && decide ((m+1)%d=0))
def audit : Nat → List Cert → Bool
  | _, [] => true
  | lo, c::s => decide (lo < c.m) && witnessOK c.m c.witness && audit c.m s

theorem readAudit (s : List Cert) (lo : Nat) (h : audit lo s = true) :
    (s.map Cert.m).Nodup ∧ ∀ m ∈ s.map Cert.m, lo < m ∧ smooth m ∧ ¬outside m := by
  induction s generalizing lo with
  | nil => simp
  | cons e s ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hn,hm⟩ := ih e.m h.2
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨fun hh => (Nat.lt_irrefl _) (hm _ hh).1,hn⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · subst x
      refine ⟨h.1.1,⟨e.a,e.b,e.c,e.d,rfl⟩,?_⟩
      rintro ⟨⟨h4,_,hp⟩,hh⟩
      have hw := h.1.2
      simp [witnessOK,hh] at hw
      rcases hw with bad|⟨⟨h1,h2⟩,h3⟩
      · omega
      · have := hp _ h1 (Nat.dvd_of_mod_eq_zero h3)
        omega
    · exact ⟨Nat.lt_trans h.1.1 (hm _ he).1,(hm _ he).2⟩

def exclusions := points.map Cert.m
theorem audited : exclusions.Nodup ∧ ∀ m ∈ exclusions, 0 < m ∧ smooth m ∧ ¬outside m :=
  readAudit points 0 (by decide +kernel)

theorem total : wt exclusions (fee 10000000) = 18959745 := by decide +kernel

theorem scale (s : List Nat) (b n : Nat) :
    b * wt s (fee n) ≤ wt s (fee (b*n)) := by
  induction s with
  | nil => simp [wt]
  | cons a s ih =>
    rw [wt,wt,Nat.mul_add]
    apply Nat.add_le_add _ ih
    unfold fee
    by_cases h : a=0
    · simp [h]
    · apply (Nat.le_div_iff_mul_le (by omega : 0<a)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem tailBound (s : List Nat) (b : Nat) (nd : s.Nodup)
    (ok : ∀ m ∈ s, smooth m ∧ outside m) :
    16 * (wt s (fee (b*10000000)) + b * 18959745) ≤ 35*(b*10000000) := by
  obtain ⟨nd',cert⟩ := audited
  have allnd : (s ++ exclusions).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nd,nd',?_⟩
    intro x hx y hy hxy
    subst y
    exact (cert x hy).2.2 (ok x hx).2
  have sm : ∀ m ∈ s ++ exclusions, smooth m := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact (ok m h).1
    · exact (cert m h).2.1
  have hb := smoothWt _ (b*10000000) allnd sm
  rw [wtApp] at hb
  have he := scale exclusions b 10000000
  rw [total] at he
  omega
end EP273

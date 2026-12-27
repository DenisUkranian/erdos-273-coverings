import Moment
import RowSlack
import ExtraSavings

/-! Nine more moduli on the extended common period, in units of
1 / 4,762,800. A deduction always comes from a class in headMods. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 10000000

def sideList := [196,490,108,150,210,162,378,486,882]

def costAt (a : RS) (h m x : Nat) : Prop :=
  (used a (945*h) m).length + x*h ≤ fee (5040*(945*h)) m

theorem stopAt (a : RS) (h m n d k w x : Nat)
    (cert : (0<m ∧ 0<n ∧ n ∈ headMods ∧ d ∣ n ∧ n ∣ m*k ∧ m*k*w=4762800 ∧
      x ≤ w ∧ cycleOK m n d k = true))
    (side : (a m%m)%d=a n%d) : costAt a h m x := by
  obtain ⟨hm,hn,live,dv,per,full,le,test⟩ := cert
  obtain ⟨j,hj,g⟩ := cycle hn dv test (a m%m) (a n) side
  have f : m ∣ m*k := Nat.dvd_mul_right _ _
  have l : a m%m+m*j < m*k := by
    have t := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at t
    have u := Nat.mod_lt (a m) hm
    omega
  have mul : m*k*(w*h) = 5040*(945*h) := by rw [←Nat.mul_assoc,full]; omega
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right h le) _)
  apply discountedFull a (945*h) m hm
    (mul ▸ Nat.dvd_trans f (Nat.dvd_mul_right _ _)) (a m%m+m*j) (m*k) (w*h) l mul
  · intro i
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans f (Nat.dvd_mul_right _ i)),
      Nat.add_zero,Nat.mod_mod,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro i
    apply already a _ n live
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans per (Nat.dvd_mul_right _ i)),
      Nat.add_zero,Nat.mod_mod,g]

theorem noSaving (a : RS) (h m : Nat) (hm : 0<m) (dv : m ∣ 4762800) :
    costAt a h m 0 := by
  have d : m ∣ 5040*(945*h) := by rw [←Nat.mul_assoc]; exact Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
  have z := unionFee a [m] (used a (945*h) m) (5040*(945*h))
    ((List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
    (by simpa using hm) (by simpa using d)
    (fun x hx => ⟨m,by simp,of_decide_eq_true (List.mem_filter.mp hx).2⟩)
  simpa only [costAt,wt,Nat.add_zero,Nat.zero_mul] using z

def fifthOK (m x : Nat) : Prop :=
  0<m ∧ 4762800=m*(5*x) ∧ 4762800=m*2*((5*x)/2) ∧ 6 ∣ m ∧ 12 ∣ m*2 ∧
  30 ∣ m*5 ∧ 4 ∣ m*2 ∧ cycleOK m 4 2 2 = true ∧ cycleOK m 6 6 1 = true ∧
  cycleOK m 10 2 5 = true ∧ cycleOK m 12 6 2 = true ∧ cycleOK m 30 6 5 = true

theorem fifth (a : RS) (h m x : Nat) (A : a 6%2 ≠ a 4%2)
    (G : a 6%2 = a 10%2 ∨ occupied a)
    (proof : fifthOK m x) : costAt a h m x := by
  obtain ⟨pos,mul,e,six,twelve,thirty,four,f,g,i,j,k⟩ := proof
  have l : m*5*x = 4762800 := by rw [Nat.mul_assoc,←mul]
  by_cases u : (a m%m)%2 = a 6%2
  case neg =>
    exact stopAt a h m 4 2 2 ((5*x)/2) x
      ⟨pos,by decide,by decide,by decide,four,e.symm,by omega,f⟩ (by omega)
  rcases G with B|O
  · exact stopAt a h m 10 2 5 x x
      ⟨pos,by decide,by decide,by decide,Nat.dvd_trans (by decide : 10 ∣ 30) thirty,l,by omega,i⟩
      (u.trans B)
  have z := O (a m%m%6) (by omega) (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] using u)
  rw [Nat.mod_mod] at z
  rcases z with t|t|t
  · exact stopAt a h m 6 6 1 (5*x) x
      ⟨pos,by decide,by decide,by decide,by simpa using six,by simpa using mul.symm,by omega,g⟩ t
  · exact stopAt a h m 12 6 2 ((5*x)/2) x
      ⟨pos,by decide,by decide,by decide,twelve,e.symm,by omega,j⟩ t
  exact stopAt a h m 30 6 5 x x ⟨pos,by decide,by decide,by decide,thirty,l,by omega,k⟩ t

def evenBlock (B C : Bool) :=
  (if C then if B then 0 else 4860 else 6075) +
  (if B && !C then 8820 else 0) + (if C then 6804 else 0) + 3240

theorem evenCharge (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2)
    (q : a 4%4 ≠ a 16%4) :
    let B := flag (a 6) (a 10) 2
    let C := flag (a 6) (a 16) 2
    evenBlock B C*h +
      wt [196,490,108,150,210] (fun m => (used a (945*h) m).length) ≤
      wt [196,490,108,150,210] (fee (5040*(945*h))) := by
  let B := flag (a 6) (a 10) 2
  let C := flag (a 6) (a 16) 2
  have p : costAt a h 196 (if C then if B then 0 else 4860 else 6075) := by
    by_cases u : a 6%2 = a 16%2
    · rw [show C = true from decide_eq_true u]
      by_cases v : a 6%2 = a 10%2
      · rw [show B = true from decide_eq_true v]
        exact noSaving a h 196 (by decide) (by decide)
      rw [show B = false from decide_eq_false v]
      by_cases g : (a 196%196)%2=a 6%2
      · exact stopAt a h 196 6 2 3 8100 4860 (by decide +kernel) g
      exact stopAt a h 196 10 2 5 4860 4860 (by decide +kernel) (by omega)
    rw [show C = false from decide_eq_false u]
    by_cases g : (a 196%196)%2=a 6%2
    · exact stopAt a h 196 6 2 3 8100 6075 (by decide +kernel) g
    by_cases f : (a 196%196)%4=a 4%4
    · exact stopAt a h 196 4 4 1 24300 6075 (by decide +kernel) f
    exact stopAt a h 196 16 4 4 6075 6075 (by decide +kernel)
      (opposite _ _ _ _ A u (Ne.symm g) q f)
  have w : costAt a h 490 3240 := by
    by_cases g : (a 490%490)%2=a 6%2
    · exact stopAt a h 490 6 2 3 3240 3240 (by decide +kernel) g
    exact stopAt a h 490 4 2 2 4860 3240 (by decide +kernel) (by omega)
  have r : costAt a h 108 (if B && !C then 8820 else 0) := by
    split
    · rename_i z
      simp [B,C,flag] at z
      by_cases g : (a 108%108)%2=a 6%2
      · exact stopAt a h 108 10 2 5 8820 8820 (by decide +kernel) (g.trans z.1)
      by_cases f : (a 108%108)%4=a 4%4
      · exact stopAt a h 108 4 4 1 44100 8820 (by decide +kernel) f
      exact stopAt a h 108 16 4 4 11025 8820 (by decide +kernel)
        (opposite _ _ _ _ A z.2 (Ne.symm g) q f)
    exact noSaving a h 108 (by decide) (by decide)
  have v : (used a (945*h) 150).length + (used a (945*h) 210).length +
      (if C then 6804 else 0)*h ≤ fee (5040*(945*h)) 150 + fee (5040*(945*h)) 210 := by
    split
    · rename_i z
      have t := of_decide_eq_true z
      have r1 : costAt a h 150 3969 := by
        by_cases g : (a 150%150)%2=a 6%2
        · exact stopAt a h 150 16 2 8 3969 3969 (by decide +kernel) (g.trans t)
        exact stopAt a h 150 4 2 2 15876 3969 (by decide +kernel) (by omega)
      have r2 : costAt a h 210 2835 := by
        by_cases g : (a 210%210)%2=a 6%2
        · exact stopAt a h 210 16 2 8 2835 2835 (by decide +kernel) (g.trans t)
        exact stopAt a h 210 4 2 2 11340 2835 (by decide +kernel) (by omega)
      unfold costAt at r1 r2
      omega
    have r1 := noSaving a h 150 (by decide) (by decide)
    have r2 := noSaving a h 210 (by decide) (by decide)
    unfold costAt at r1 r2
    omega
  unfold costAt at p w r
  simp only [B,C] at p r v
  simp only [evenBlock,wt,Nat.add_mul]
  omega

def sideGain (A B C U : Bool) :=
  if A then 0 else evenBlock B C + (if B || U then 11440 else 0)

theorem sideBound (a : RS) (h : Nat) (q : a 4%4 ≠ a 16%4) (U : Bool)
    (ok : U = true → occupied a) :
    sideGain (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2) (flag (a 6) (a 16) 2) U * h +
    wt sideList (fun m => (used a (945*h) m).length) ≤ wt sideList (fee (5040*(945*h))) := by
  by_cases A : a 6%2 = a 4%2
  · rw [show flag (a 6) (a 4) 2 = true from decide_eq_true A]
    simp only [sideGain,if_true,Nat.zero_mul,Nat.zero_add]
    apply Distortion.wtMono
    intro m hm
    have c := of_decide_eq_true (List.all_eq_true.mp
      (show sideList.all (fun n => decide (0<n ∧ n ∣ 4762800)) = true by decide) m hm)
    simpa [costAt] using noSaving a h m c.1 c.2
  have w := evenCharge a h A q
  have more : (if flag (a 6) (a 10) 2 || U then 11440 else 0)*h +
      wt [162,378,486,882] (fun m => (used a (945*h) m).length) ≤
        wt [162,378,486,882] (fee (5040*(945*h))) := by
    split
    · rename_i g
      have t : a 6%2 = a 10%2 ∨ occupied a := by
        rcases Bool.or_eq_true_iff.mp g with b|b
        · exact .inl (of_decide_eq_true b)
        exact .inr (ok b)
      have m := fifth a h 162 5880 A t (by unfold fifthOK; decide +kernel)
      have n := fifth a h 378 2520 A t (by unfold fifthOK; decide +kernel)
      have r := fifth a h 486 1960 A t (by unfold fifthOK; decide +kernel)
      have s := fifth a h 882 1080 A t (by unfold fifthOK; decide +kernel)
      unfold costAt at m n r s
      simp only [wt]
      omega
    simp only [Nat.zero_mul,Nat.zero_add]
    apply Distortion.wtMono
    intro m hm
    have c := of_decide_eq_true (List.all_eq_true.mp
      (show [162,378,486,882].all (fun n => decide (0<n ∧ n ∣ 4762800)) = true by decide) m hm)
    simpa [costAt] using noSaving a h m c.1 c.2
  rw [show flag (a 6) (a 4) 2 = false from decide_eq_false A]
  simp only [sideList,sideGain, Bool.false_eq_true, if_false,Nat.add_mul,wt] at w more ⊢
  omega

end EP273.RowProof

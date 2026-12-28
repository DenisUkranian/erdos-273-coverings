import PrefixRecurrence

/-! Denominator-consistent composition of the full raw prefix stage.
The proof deliberately carries the actual finite aligned prior law as
an input, so a missing arithmetic table or unproved coverage model
cannot masquerade as a verified coefficient. -/
namespace EP273.PrefixAssembly
open EP273.ConditionalHinge
open EP273.PrefixCore
set_option autoImplicit false

/-- Exact normalized source coefficient inequality:
the integer rawCoeff is a Q-scaled upper of
w/(S*N) × (c*N*h-delta*qpow)_+ /(den*qpow). -/
theorem rawCoeff_scaled (w c delta qpow N den S Q h : Nat)
    (hc : 0<c) (hN : 0<N) (hq : 0<qpow) (hd : 0<den) (hS : 0<S) :
    Q*w*(c*N*h-delta*qpow) ≤
      den*S*N*qpow*rawCoeff w c delta qpow N den S Q h := by
  have H := rawCoeff_upper w c delta qpow N den S Q h hc hN hq hd hS
  have h1 : w*c*Q*(den*N*S)*h = (den*S)*(Q*w*(c*N*h)) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h2 : w*delta*Q*(den*qpow*S)= (den*S)*(Q*w*(delta*qpow)) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h3 : den*qpow*S*(den*N*S)*rawCoeff w c delta qpow N den S Q h =
    (den*S)*(den*S*N*qpow*rawCoeff w c delta qpow N den S Q h) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [h1,h2,h3,←Nat.mul_sub,←Nat.mul_sub] at H
  exact Nat.le_of_mul_le_mul_left H (Nat.mul_pos hd hS)

/-- Prior divisor counts may vary. Choose a common positive multiple
L, and ratio=L/N for each key. This yields one uniform denominator
for all Jensen summands. -/
theorem rawCoeff_common (w c delta qpow N den S Q h L ratio : Nat)
    (hc : 0<c) (hN : 0<N) (hq : 0<qpow) (hd : 0<den) (hS : 0<S)
    (hL : ratio*N=L) :
    Q*(w*(ratio*(c*N*h-delta*qpow))) ≤
      den*S*L*qpow*rawCoeff w c delta qpow N den S Q h := by
  have H := Nat.mul_le_mul_left ratio
    (rawCoeff_scaled w c delta qpow N den S Q h hc hN hq hd hS)
  rw [←hL]
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

/-- For an unresolved exact shift, the D implementation splits the
q² contribution into a linear term while keeping the q¹ hinge. -/
theorem q12_split (q c N delta H1 H2 : Nat) :
    c*N*(q*H1+H2)-delta*q*q ≤
      q*(c*N*H1-delta*q)+c*N*H2 := by
  have h1 : c*N*(q*H1+H2)=q*(c*N*H1)+c*N*H2 := by
    rw [Nat.mul_add]
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h2 : delta*q*q=q*(delta*q) := by simp [Nat.mul_comm]
  rw [h1,h2,Nat.mul_sub]
  omega

theorem wt_flatMap {α β : Type} (xs : List α) (f : α→List β) (g : β→Nat) :
    wt (xs.flatMap f) g=wt xs (fun x => wt (f x) g) := by
  have append (u v : List β) : wt (u++v) g=wt u g+wt v g := by
    induction u with
    | nil => simp [wt]
    | cons x u ih => simp [wt,ih,Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons,append,wt,ih]

theorem wt_one_key {κ : Type} [DecidableEq κ] (keys : List κ)
    (k : κ) (a : Nat) (hnd : keys.Nodup) (hm : k∈keys) :
    wt keys (fun z => if z=k then a else 0)=a := by
  induction keys with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hm
    rcases hm with h|h
    · subst x
      simp only [wt,if_pos rfl]
      have hz : wt xs (fun z => if z=k then a else 0)=0 := by
        calc
          _ = wt xs (fun _ => 0) := by
            apply wt_congr
            intro z hz
            have hn : z≠k := by intro he; exact hnd.1 (he ▸ hz)
            simp [hn]
          _ = 0 := wt_zero xs
      simp [hz]
    · have hn : x≠k := by intro he; exact hnd.1 (he.symm ▸ h)
      simp [wt,hn,ih hnd.2 h]

def bucketMass {α κ : Type} [DecidableEq κ]
    (rows : List α) (key : α→κ) (mass : α→Nat) (k : κ) : Nat :=
  wt rows (fun r => if key r=k then mass r else 0)

/-- Exact aggregation of all occurrence weights under a complete
non-repeating key roster. Residue collisions are summed, not removed. -/
theorem grouped_occurrence_sum {α κ : Type} [DecidableEq κ]
    (rows : List α) (keys : List κ) (key : α→κ) (mass : α→Nat)
    (value : κ→Nat) (hnd : keys.Nodup)
    (hkey : ∀ x∈rows,key x∈keys) :
    wt keys (fun k => bucketMass rows key mass k*value k) =
      wt rows (fun x => mass x*value (key x)) := by
  induction rows with
  | nil => simp [bucketMass,wt,wt_zero]
  | cons x xs ih =>
    simp only [bucketMass,wt,Nat.add_mul]
    rw [wt_add]
    have hz : wt keys (fun k => (if key x=k then mass x else 0)*value k) =
        mass x*value (key x) := by
      calc
        _ = wt keys (fun k => if k=key x then mass x*value (key x) else 0) := by
          apply wt_congr
          intro k hk
          by_cases he : k=key x
          · simp [he]
          · have hh : key x≠k := fun h => he h.symm
            simp [he,hh]
        _ = _ := wt_one_key keys _ _ hnd (hkey x (by simp))
    rw [hz]
    exact congrArg (fun x' => mass x*value (key x)+x')
      (ih (fun z hz => hkey z (by simp [hz])))

/-- Actual prior valuation states have lists of retained divisors.
No independence of actual residue assignments is asserted here. The
capped-law alignment must establish the supplied conditional bound. -/
def occurrences {α β : Type} (states : List α) (divs : α→List β) : List (α×β) :=
  states.flatMap (fun s => (divs s).map (fun v => (s,v)))

theorem wt_map_pairs {α β : Type} (s : α) (vs : List β) (g : α×β→Nat) :
    wt (vs.map (fun v => (s,v))) g=wt vs (fun v => g (s,v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [wt,ih]

/-- Integration of Jensen over the true finite prior law, followed by
safe pointwise height replacement and exact aggregation by (N,key).
All weights may be integer numerators of any common denominator. -/
theorem actual_jensen_to_keys {α β κ : Type} [DecidableEq κ]
    (states : List α) (divs : α→List β) (mu : α→Nat)
    (height : α→β→Nat) (keys : List κ) (key : α×β→κ)
    (upper N ratio : κ→Nat) (L c delta qpow : Nat)
    (hnd : keys.Nodup) (hkey : ∀ x∈occurrences states divs,key x∈keys)
    (hN : ∀ s∈states,∀ v∈divs s,N (key (s,v))=(divs s).length)
    (hdiv : ∀ k∈keys,ratio k*N k=L)
    (hheight : ∀ s∈states,∀ v∈divs s,height s v≤upper (key (s,v)))
    (R : α→Nat) (hR : ∀ s∈states,R s*(divs s).length=L)
    (hratio : ∀ s∈states,∀ v∈divs s,ratio (key (s,v))=R s) :
    wt states (fun s => mu s*(L*(c*wt (divs s) (height s)-delta*qpow))) ≤
      wt keys (fun k => bucketMass (occurrences states divs) key
        (fun x => mu x.1) k*(ratio k*(c*N k*upper k-delta*qpow))) := by
  rw [grouped_occurrence_sum _ _ _ _ _ hnd hkey]
  unfold occurrences
  rw [wt_flatMap]
  apply wt_mono
  intro s hs
  rw [wt_map_pairs]
  change mu s*(L*(c*wt (divs s) (height s)-delta*qpow))≤wt (divs s) (fun v => mu s*(ratio (key (s,v))*(c*N (key (s,v))*upper (key (s,v))-delta*qpow)))
  rw [wt_mul_left,←hR s hs]
  apply Nat.mul_le_mul_left
  have hj := jensen_divisors (divs s) (fun v => c*height s v) (delta*qpow)
  rw [wt_mul_left] at hj
  have h1 := Nat.mul_le_mul_left (R s) hj
  rw [Nat.mul_assoc]
  apply Nat.le_trans h1
  rw [←wt_mul_left]
  apply wt_mono
  intro v hv
  rw [hN s hs v hv,hratio s hs v hv]
  apply Nat.mul_le_mul_left
  have hh : (divs s).length*(c*height s v)≤c*(divs s).length*upper (key (s,v)) := by
    have hh' := Nat.mul_le_mul_left (c*(divs s).length) (hheight s hs v hv)
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh'
  exact Nat.sub_le_sub_right hh _

/-- The retained per-key lower atom ledger can be at a different
scale S from the exact prior law scale A. The correction is a positive
first-moment difference, and it is charged only once. -/
theorem stage_coeff_upper {κ : Type} (keys : List κ)
    (actual lower N ratio H : κ→Nat)
    (A S Z L c delta qpow den Q Hmax : Nat)
    (hA : 0<A) (hS : 0<S) (hc : 0<c) (hq : 0<qpow) (hd : 0<den)
    (hN : ∀ k∈keys,0<N k)
    (hL : ∀ k∈keys,ratio k*N k=L)
    (hLow : ∀ k∈keys,A*lower k≤S*actual k)
    (hH : ∀ k∈keys,H k≤Hmax)
    (hZ : wt keys actual≤Z) :
    Q*S*wt keys (fun k => actual k*(ratio k*(c*N k*H k-delta*qpow))) ≤
      A*(den*S*L*qpow)*wt keys (fun k => rawCoeff (lower k) c delta qpow (N k) den S Q (H k))+
      Q*(S*Z-A*wt keys lower)*(L*c*Hmax) := by
  let cost := fun k : κ => ratio k*(c*N k*H k-delta*qpow)
  let coef := fun k : κ => rawCoeff (lower k) c delta qpow (N k) den S Q (H k)
  have hcmax : ∀ k∈keys,cost k≤L*c*Hmax := by
    intro k hk
    have h1 := Nat.mul_le_mul_left (ratio k) (Nat.sub_le (c*N k*H k) (delta*qpow))
    have h2 : ratio k*(c*N k*H k)=L*c*H k := by
      rw [←hL k hk]
      simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left _ (hH k hk))
  have hmiss := missing_mass_bound keys (fun k => S*actual k)
    (fun k => A*lower k) cost (S*Z) (L*c*Hmax) hLow hcmax (by
      rw [wt_mul_left]
      exact Nat.mul_le_mul_left S hZ)
  have hw1 : wt keys (fun k => S*actual k*cost k) =
      S*wt keys (fun k => actual k*cost k) := by
    rw [←wt_mul_left]
    apply wt_congr
    intro k hk
    exact Nat.mul_assoc _ _ _
  have hw2 : wt keys (fun k => A*lower k*cost k) =
      A*wt keys (fun k => lower k*cost k) := by
    rw [←wt_mul_left]
    apply wt_congr
    intro k hk
    exact Nat.mul_assoc _ _ _
  rw [hw1,hw2,wt_mul_left] at hmiss
  have hscaled := Nat.mul_le_mul_left Q hmiss
  rw [Nat.mul_add] at hscaled
  have hcoef : Q*wt keys (fun k => lower k*cost k) ≤
      (den*S*L*qpow)*wt keys coef := by
    rw [←wt_mul_left,←wt_mul_left]
    apply wt_mono
    intro k hk
    exact rawCoeff_common (lower k) c delta qpow (N k) den S Q (H k) L (ratio k)
      hc (hN k hk) hq hd hS (hL k hk)
  have hcoef' := Nat.mul_le_mul_left A hcoef
  have HE : Q*(A*wt keys (fun k => lower k*cost k)) =
      A*(Q*wt keys (fun k => lower k*cost k)) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [HE] at hscaled
  have hfinal := Nat.le_trans hscaled (Nat.add_le_add_right hcoef' _)
  simpa [cost,coef,Nat.mul_assoc] using hfinal

/-- End-to-end normalized one-stage statement for the raw exact-v
hinge. Its lower atom hypothesis is precisely the recurrence result
that still needs instantiation for the archived large tables. -/
theorem assembled_stage_bound {α β κ : Type} [DecidableEq κ]
    (states : List α) (divs : α→List β) (mu : α→Nat)
    (height : α→β→Nat) (keys : List κ) (key : α×β→κ)
    (upper N ratio lower : κ→Nat) (R : α→Nat)
    (A S Z L c delta qpow den Q Hmax : Nat)
    (hA : 0<A) (hS : 0<S) (hc : 0<c) (hq : 0<qpow) (hd : 0<den)
    (hnd : keys.Nodup) (hkey : ∀ x∈occurrences states divs,key x∈keys)
    (hN : ∀ s∈states,∀ v∈divs s,N (key (s,v))=(divs s).length)
    (hNpos : ∀ k∈keys,0<N k)
    (hdiv : ∀ k∈keys,ratio k*N k=L)
    (hheight : ∀ s∈states,∀ v∈divs s,height s v≤upper (key (s,v)))
    (hR : ∀ s∈states,R s*(divs s).length=L)
    (hratio : ∀ s∈states,∀ v∈divs s,ratio (key (s,v))=R s)
    (hLow : ∀ k∈keys,A*lower k≤S*bucketMass (occurrences states divs) key (fun x => mu x.1) k)
    (hH : ∀ k∈keys,upper k≤Hmax)
    (hZ : wt keys (bucketMass (occurrences states divs) key (fun x => mu x.1))≤Z) :
    Q*S*wt states (fun s => mu s*(L*(c*wt (divs s) (height s)-delta*qpow))) ≤
      A*(den*S*L*qpow)*wt keys (fun k =>
        rawCoeff (lower k) c delta qpow (N k) den S Q (upper k))+
      Q*(S*Z-A*wt keys lower)*(L*c*Hmax) := by
  have hj := actual_jensen_to_keys states divs mu height keys key upper N ratio L
    c delta qpow hnd hkey hN hdiv hheight R hR hratio
  have hk := stage_coeff_upper keys
    (bucketMass (occurrences states divs) key (fun x => mu x.1))
    lower N ratio upper A S Z L c delta qpow den Q Hmax
    hA hS hc hq hd hNpos hdiv hLow hH hZ
  exact Nat.le_trans (Nat.mul_le_mul_left (Q*S) hj) hk

/-- Exact grouped second-power linear coefficient using a common
shifted residue key. Thus no extra upward rounding is needed for each
prior N, and the actual raw D assembly is covered. -/
theorem secondPowerGrouped {κ ρ : Type} [DecidableEq ρ]
    (keys : List κ) (groups : List ρ) (shift2 : κ→ρ) (w : κ→Nat)
    (H2 : ρ→Nat) (c Q den S q : Nat) (hd : 0<den) (hS : 0<S) (hq : 0<q)
    (hnd : groups.Nodup) (hkey : ∀ k∈keys,shift2 k∈groups) :
    Q*c*wt keys (fun k => w k*H2 (shift2 k))≤
      den*S*q*q*wt groups (fun r =>
        H2 r*ceilDiv (Q*c*bucketMass keys shift2 w r) (den*S*q*q)) := by
  rw [←grouped_occurrence_sum keys groups shift2 w H2 hnd hkey]
  rw [←wt_mul_left,←wt_mul_left]
  apply wt_mono
  intro r hr
  have hpos : 0<den*S*q*q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hS) hq) hq
  have hh := Nat.mul_le_mul_right (H2 r) (ceil_ge (Q*c*bucketMass keys shift2 w r) _ hpos)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

/-- Raw D bound: split q¹ and q², preserve exact integer count N,
then group the q² first moment by shifted residue before rounding.
This is exactly the conservative shape of the C++ A/B accumulation. -/
theorem D_grouped_upper {κ ρ : Type} [DecidableEq ρ]
    (keys : List κ) (groups : List ρ) (shift2 : κ→ρ)
    (w N ratio H1 : κ→Nat) (H2 : ρ→Nat)
    (L c delta q den S Q : Nat)
    (hc : 0<c) (hd : 0<den) (hS : 0<S) (hq : 0<q)
    (hN : ∀ k∈keys,0<N k) (hL : ∀ k∈keys,ratio k*N k=L)
    (hnd : groups.Nodup) (hkey : ∀ k∈keys,shift2 k∈groups) :
    Q*wt keys (fun k => w k*(ratio k*
      (c*N k*(q*H1 k+H2 (shift2 k))-delta*q*q))) ≤
      den*S*L*q*q*
      (wt keys (fun k => rawCoeff (w k) c delta q (N k) den S Q (H1 k))+
        wt groups (fun r => H2 r*ceilDiv (Q*c*bucketMass keys shift2 w r) (den*S*q*q))) := by
  let first := fun k : κ => rawCoeff (w k) c delta q (N k) den S Q (H1 k)
  let second := fun r : ρ => H2 r*ceilDiv (Q*c*bucketMass keys shift2 w r) (den*S*q*q)
  have hp : Q*wt keys (fun k => w k*(ratio k*
      (c*N k*(q*H1 k+H2 (shift2 k))-delta*q*q)))≤
      den*S*L*q*q*wt keys first+L*(Q*c*wt keys (fun k => w k*H2 (shift2 k))) := by
    rw [←wt_mul_left,←wt_mul_left,←wt_mul_left,←wt_mul_left,←wt_add]
    apply wt_mono
    intro k hk
    have hs := Nat.mul_le_mul_left (Q*w k*ratio k)
      (q12_split q c (N k) delta (H1 k) (H2 (shift2 k)))
    have hs' : Q*(w k*(ratio k*(c*N k*(q*H1 k+H2 (shift2 k))-delta*q*q)))≤
      q*(Q*(w k*(ratio k*(c*N k*H1 k-delta*q))))+
        L*(Q*c*(w k*H2 (shift2 k))) := by
      rw [←hL k hk]
      simpa [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hs
    have hf := Nat.mul_le_mul_left q (rawCoeff_common (w k) c delta q (N k) den S Q
      (H1 k) L (ratio k) hc (hN k hk) hq hd hS (hL k hk))
    have hf' : q*(Q*(w k*(ratio k*(c*N k*H1 k-delta*q))))≤
      den*S*L*q*q*first k := by
      simpa [first,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hf
    exact Nat.le_trans hs' (Nat.add_le_add_right hf' _)
  have ht := Nat.mul_le_mul_left L
    (secondPowerGrouped keys groups shift2 w H2 c Q den S q hd hS hq hnd hkey)
  have ht' : L*(Q*c*wt keys (fun k => w k*H2 (shift2 k))) ≤
      den*S*L*q*q*wt groups second := by
    simpa [second,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht
  have hf := Nat.le_trans hp (Nat.add_le_add_left ht' (den*S*L*q*q*wt keys first))
  rw [←Nat.mul_add] at hf
  exact hf

#print axioms assembled_stage_bound
#print axioms secondPowerGrouped
#print axioms D_grouped_upper
#print axioms rawCoeff_scaled
#print axioms rawCoeff_common
#print axioms q12_split
#print axioms grouped_occurrence_sum
#print axioms actual_jensen_to_keys
#print axioms stage_coeff_upper
end EP273.PrefixAssembly

import OuterLiteralEvents273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem dummy_update_depends (P : ProductSpace) (f : Assignment→Nat) (hf : Depends f P.coords)
    (p d : Nat) : Depends (fun x=>f (update x p d)) (P.coords.erase p) := by
  intro x y h
  apply hf
  intro q hq
  by_cases he:q=p
  · simp [update,he]
  · simp [update,he,h q ((List.mem_erase_of_ne he).mpr hq)]

theorem update_fixed (x : Assignment) (p d : Nat) (hx : x p=d) : update x p d=x := by
  funext q
  by_cases h:q=p
  · simp [update,h,hx]
  · simp [update,h]

theorem erase_not_mem_of_nodup (xs : List Nat) (p : Nat) (h : xs.Nodup) : p∉xs.erase p := by
  induction xs with
  | nil=>simp
  | cons q qs ih=>
    have hn:=List.nodup_cons.mp h
    by_cases he:q=p
    · subst q; simpa using hn.1
    · simp [List.erase_cons,he,ih hn.2,Ne.symm he]

theorem dummy_inflation (P : ProductSpace) (f : Assignment→Nat) (p d : Nat)
    (hnd : P.coords.Nodup) (hp : p∈P.coords) (ha : (P.atoms p).Nodup)
    (hd : d∈P.atoms p) (hTot : 0<totalMass P P.coords)
    (hf : Depends f P.coords) (hm : ∀ x,f x≤f (update x p d)) :
    mass P f*P.weight p d≤mass P (fun x=>f x*atomIndicator p d x)*coordMass P p := by
  let g : Assignment→Nat := fun x=>f (update x p d)
  have hg : Depends g (P.coords.erase p) := dummy_update_depends P f hf p d
  have he : (fun x=>f x*atomIndicator p d x)=(fun x=>atomIndicator p d x*g x) := by
    funext x
    by_cases h:x p=d
    · simp [atomIndicator,h,g,update_fixed x p d h]
    · simp [atomIndicator,h]
  have hind := mass_disjoint_product P [p] (P.coords.erase p) (atomIndicator p d) g
    (atom_depends p d) hg (fun q hq=>by
      have h:q=p := by simpa using hq
      subst q
      exact erase_not_mem_of_nodup P.coords p hnd)
  rw [←he] at hind
  have ha' := atom_mass_ratio P p d hnd hp ha hd
  have hmono : mass P f≤mass P g := mass_mono P f g hm
  apply Nat.le_of_mul_le_mul_right _ hTot
  calc
    _≤(mass P g*P.weight p d)*totalMass P P.coords := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono)
    _=(totalMass P P.coords*P.weight p d)*mass P g := by ac_rfl
    _=(mass P (atomIndicator p d)*coordMass P p)*mass P g := by rw [ha']
    _=(mass P (atomIndicator p d)*mass P g)*coordMass P p := by ac_rfl
    _=(mass P (fun x=>f x*atomIndicator p d x)*totalMass P P.coords)*coordMass P p := by rw [hind]
    _=_ := by ac_rfl

def realIndicator (p d : Nat) (x : Assignment) : Nat := if x p=d then 0 else 1

theorem dummy_real_split (P : ProductSpace) (f : Assignment→Nat) (p d : Nat) :
    mass P f=mass P (fun x=>f x*atomIndicator p d x)+mass P (fun x=>f x*realIndicator p d x) := by
  have he : f=(fun x=>f x*atomIndicator p d x+f x*realIndicator p d x) := by
    funext x
    by_cases h:x p=d <;> simp [atomIndicator,realIndicator,h]
  calc
    _=mass P (fun x=>f x*atomIndicator p d x+f x*realIndicator p d x) := congrArg (mass P) he
    _=_ := expect_add P P.coords _ _ zeroAssignment

theorem real_deflation (P : ProductSpace) (f : Assignment→Nat) (p d : Nat)
    (hnd : P.coords.Nodup) (hp : p∈P.coords) (ha : (P.atoms p).Nodup)
    (hd : d∈P.atoms p) (hTot : 0<totalMass P P.coords)
    (hf : Depends f P.coords) (hm : ∀ x,f x≤f (update x p d)) :
    mass P (fun x=>f x*realIndicator p d x)*coordMass P p≤mass P f*(coordMass P p-P.weight p d) := by
  have h:=dummy_inflation P f p d hnd hp ha hd hTot hf hm
  have hs:=dummy_real_split P f p d
  have hw : P.weight p d≤coordMass P p := nsum_term_le _ _ _ hd
  rw [Nat.mul_sub]
  have he := congrArg (fun v=>v*coordMass P p) hs
  change mass P f*coordMass P p = (mass P (fun x=>f x*atomIndicator p d x)+mass P (fun x=>f x*realIndicator p d x))*coordMass P p at he
  rw [Nat.add_mul] at he
  omega

#print axioms dummy_inflation
#print axioms real_deflation
end EP273.CliqueLLL

/- Frontier checkpoint joining: a certificate can be resumed on disjoint
prefixes. Neither a failed nor capped branch may be treated as closed. -/
theorem frontier_join {Family Prefix : Type}
    (legal covers : Family → Prop)
    (fits : Prefix → Family → Prop)
    (prefixes : List Prefix)
    (exhaustive : ∀ F, legal F → covers F →
      ∃ p ∈ prefixes, fits p F)
    (proved : ∀ p ∈ prefixes, ∀ F, legal F → fits p F → ¬ covers F) :
    ∀ F, legal F → ¬ covers F := by
  intro F hF hCover
  obtain ⟨p,hp,hM⟩ := exhaustive F hF hCover
  exact proved p hp F hF hM hCover

#print axioms frontier_join

/-- A closed coarse-prefix case can be retained while other cases are
replaced by independently exhaustive finer-prefix case splits. -/
theorem mixed_frontier_join {Family Coarse Fine : Type}
    (legal covers : Family → Prop)
    (fitsC : Coarse → Family → Prop) (fitsF : Fine → Family → Prop)
    (coarse : List Coarse) (doneC : Coarse → Prop)
    (fine : Coarse → List Fine)
    (exhaustive : ∀ F, legal F → covers F →
      ∃ p ∈ coarse, fitsC p F)
    (provedC : ∀ p ∈ coarse, doneC p →
      ∀ F, legal F → fitsC p F → ¬ covers F)
    (refine : ∀ p ∈ coarse, ¬ doneC p →
      ∀ F, legal F → covers F → fitsC p F →
      ∃ r ∈ fine p, fitsF r F)
    (provedF : ∀ p ∈ coarse, ¬ doneC p → ∀ r ∈ fine p,
      ∀ F, legal F → fitsF r F → ¬ covers F) :
    ∀ F, legal F → ¬ covers F := by
  intro F hF hcover
  obtain ⟨p,hp,hc⟩ := exhaustive F hF hcover
  by_cases hd : doneC p
  · exact provedC p hp hd F hF hc hcover
  · obtain ⟨r,hr,hfit⟩ := refine p hp hd F hF hcover hc
    exact provedF p hp hd r hr F hF hfit hcover

#print axioms mixed_frontier_join

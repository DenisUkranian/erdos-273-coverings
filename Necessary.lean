import Seven
namespace EP273

/-- Any additional classes completing a cover have total reciprocal mass > 1/300.
There is no restriction on the prime factors of the additional moduli. -/
theorem necessary (l extra : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (hb : 0<b) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : covers a (l ++ extra)) : size b < 300 * wt extra (fee (size b)) := by
  have h := seven l a nd ok b hb (fun m hm => div m (List.mem_append_left _ hm))
  refine Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ ?_)
  apply unionFee a _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩
end EP273

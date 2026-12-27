import SideCosts
namespace EP273.RowProof
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem sideListOK (m : Nat) (hm : m ∈ sideList) : smooth m ∧ outside m := by
  have test : sideList.all (fun k => decide (4 ≤ k) &&
      (List.range (k+1)).all (fun d => decide (d ≤ 1 ∨ (k+1)%d ≠ 0))) = true := by decide +kernel
  have both := List.all_eq_true.mp test m hm
  simp only [Bool.and_eq_true] at both
  obtain ⟨h,g⟩ := both
  have v := of_decide_eq_true h
  have e : eligible m := by
    refine ⟨v,by omega,?_⟩
    intro d hd dv
    have le := Nat.le_of_dvd (Nat.succ_pos m) dv
    by_cases lt : d < m+1
    · have u := of_decide_eq_true (List.all_eq_true.mp g d (List.mem_range.mpr lt))
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    · omega
  refine ⟨?_,e,?_⟩ <;> simp only [sideList,List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,0,0,2,rfl⟩
    · exact ⟨0,0,1,2,rfl⟩
    · exact ⟨1,3,0,0,rfl⟩
    · exact ⟨0,1,2,0,rfl⟩
    · exact ⟨0,1,1,1,rfl⟩
    · exact ⟨0,4,0,0,rfl⟩
    · exact ⟨0,3,0,1,rfl⟩
    · exact ⟨0,5,0,0,rfl⟩
    · exact ⟨0,2,0,2,rfl⟩
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end EP273.RowProof

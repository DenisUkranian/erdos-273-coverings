import Budget

/-! A small diagnostic for the strength of the bare second moment. -/
namespace EP273.Distortion
def sample : Step := ⟨11,3,2,[22,66,88,198,330,352,396,462]⟩

theorem sampleLegal : legal (size 1) [sample] := by
  simp only [legal,sample,List.mem_cons,List.not_mem_nil]
  refine ⟨by decide,by decide,by decide,?_,True.intro⟩
  intro m h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | decide

set_option maxHeartbeats 3000000 in
theorem sampleBudget :
    23 * (size 1 * scale [sample]) < 1000 * budget (size 1) [sample] ∧
    1000 * budget (size 1) [sample] < 24 * (size 1 * scale [sample]) := by
  decide +kernel
end EP273.Distortion

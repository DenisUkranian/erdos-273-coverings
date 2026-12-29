import ActualUniformBaselineCoverage273
namespace EP273.ActualUniformBaseline
open EP273.PrimePowerCoordinates EP273.ActualSmoothRoot EP273.UniformBaselineAssembly EP273.UniformBaselineMetadata
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
theorem extra_bits : goodBits 96000 EP273.BaselineExtraRegistry.keys=requiredExtraWord := by decide
theorem all_source_coverage : goodBits 96000 sourceKeys=2^EP273.Reduction.rowCount-1 :=
  coverage_of_exact_extra extra_bits
theorem actual_uniform_096
    (fs : List (Nat×Nat)) (hAxes : GoodAxes fs) (hN : 0<axisProd fs)
    (k : Nat) (hP : commonPeriod fs=k*commonQ) (xs : List Actual)
    (hn : (xs.map Prod.fst).Nodup) (hx : ∀ a∈xs,actualOK (commonPeriod fs) a)
    (id : Nat) (hid : id<EP273.Reduction.rowCount) :
    commonPeriod fs*96000≤1000000*actualResidual (commonPeriod fs) (EP273.Reduction.rowWord id) xs :=
  uniform_of_source_coverage all_source_coverage fs hAxes hN k hP xs hn hx id hid
theorem actual_uniform_096_even_period
    (n k : Nat) (hnpos : 0<n) (hP : 2*n=k*commonQ) (xs : List Actual)
    (hn : (xs.map Prod.fst).Nodup) (hx : ∀ a∈xs,actualOK (2*n) a)
    (id : Nat) (hid : id<EP273.Reduction.rowCount) :
    2*n*96000≤1000000*actualResidual (2*n) (EP273.Reduction.rowWord id) xs :=
  uniform_even_period_of_source_coverage all_source_coverage n k hnpos hP xs hn hx id hid
end EP273.ActualUniformBaseline
#print axioms EP273.ActualUniformBaseline.all_source_coverage
#print axioms EP273.ActualUniformBaseline.actual_uniform_096
#print axioms EP273.ActualUniformBaseline.actual_uniform_096_even_period

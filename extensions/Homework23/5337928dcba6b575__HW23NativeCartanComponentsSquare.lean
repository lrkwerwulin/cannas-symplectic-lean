import CannasHarness.HW23ActualCartanDifferential

/-! The two genuine components of the original Cartan differentiation
have square zero individually. The mixed Cartan relation is separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem invariantNativeExteriorDerivative_square (n : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (a : invariantForms IM M) :
    invariantNativeExteriorDerivative M (n+1) hR (invariantNativeExteriorDerivative M n hR a) = 0 := by
  apply Subtype.ext
  funext p
  let q := extChartAt IM p p
  let A := chartNativeAlternating M n p a.val
  let b := invariantNativeExteriorDerivative M n hR a
  have ht : q ∈ (extChartAt IM p).target :=
    (extChartAt IM p).map_source (mem_extChartAt_source p)
  have hg : chartNativeAlternating M (n+1) p b.val =ᶠ[𝓝 q] extDeriv A := by
    filter_upwards [(standardExtChartTarget_open M p).mem_nhds ht] with x hx
    exact chartNativeAlternating_of_invariantNativeExteriorDerivative M n hR a p hx
  have hw : ContDiffAt ℝ ∞ A q :=
    chartNativeAlternating_smoothAt_of_germ M n p p (mem_extChartAt_source p) a.val (a.prop.1 p)
  have hw₂ : ContDiffAt ℝ 2 A q := (contDiffAt_infty.mp hw) 2
  have hz : extDeriv (extDeriv A) q = 0 := extDeriv_extDeriv_apply hw₂ (by simp)
  let K : EA (Module.Dual ℝ E) →ₐ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
    ExteriorAlgebra.map (chartOutLinear M p p).dualMap
  change K (realizeAlternatingLinear (n+1+1)
    (extDeriv (chartNativeAlternating M (n+1) p b.val) q)) = 0
  rw [hg.extDeriv_eq,hz,map_zero,map_zero]

theorem nativeOrdinaryD_square_full
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (a : invariantForms IM M) :
    nativeOrdinaryD M hR (nativeOrdinaryD M hR a) = 0 := by
  have he : nativeOrdinaryD M hR a =
      ∑ k ∈ Finset.range (Module.finrank ℝ E+1), invariantNativeExteriorDerivative M k hR a := by
    simp only [nativeOrdinaryD,LinearMap.sum_apply,invariantDByDegreeLinear_apply]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [nativeOrdinaryD_eq_sameDegree M hR (k+1) (invariantNativeExteriorDerivative M k hR a)
    (invariantNativeExteriorDerivative_degree M k hR a)]
  exact invariantNativeExteriorDerivative_square M k hR a

theorem actualCartanOrdinary_square_full
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (a : invariantForms IM M) :
    actualCartanOrdinary M h (actualCartanOrdinary M h a) = 0 :=
  nativeOrdinaryD_square_full M (circleRotation_C2_of_nativeTime M h) a

omit [FiniteDimensional ℝ E] in
theorem actualCartanContraction_square_full
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (a : invariantForms IM M) :
    actualCartanContraction M h (actualCartanContraction M h a) = 0 := by
  apply Subtype.ext
  funext p
  change fibreInsert (evaluateTangent IM M (circleOrbitField IM M p))
    (fibreInsert (evaluateTangent IM M (circleOrbitField IM M p)) (a.val p)) = 0
  exact fibreInsert_squared_zero _ _

#print axioms invariantNativeExteriorDerivative_square
#print axioms nativeOrdinaryD_square_full
#print axioms actualCartanOrdinary_square_full
#print axioms actualCartanContraction_square_full

end CannasHarness.HW23

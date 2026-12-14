import CannasHarness.HW23FiniteManifoldOneExterior

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra Topology
open scoped BigOperators Manifold
open CannasHarness.HW23

namespace CannasHarness.HW23.RawNativeChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 2 M]
local notation "IM" => 𝓘(ℝ,E)

theorem two_vector_pairing_injective (a b : ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (ha : a ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) (hb : b ∈ ⋀[ℝ]^2 (Module.Dual ℝ E))
    (h : ∀ u v : E, algebraMapInv (fibreInsert (evalVector v) (fibreInsert (evalVector u) a)) =
      algebraMapInv (fibreInsert (evalVector v) (fibreInsert (evalVector u) b))) :
    a = b :=
  evaluateTwo_separates modelFrame modelCoframe modelCoframe_resolution ha hb h

theorem literal_exterior_at_chart {J : Type*} [Fintype J]
    (x p : M) (hx : p ∈ (extChartAt IM x).source)
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : DifferentiableAt ℝ
      (fun q : E => (w ((extChartAt IM x).symm q)).comp
            (show E →L[ℝ] TangentSpace IM ((extChartAt IM x).symm q) from
              mfderiv IM IM (extChartAt IM x).symm q))
      (extChartAt IM x p)) :
    dOneNativeAt M w p ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TangentSpace IM p)) ∧
    dOneNativeAt M w p = ExteriorAlgebra.map (show TangentSpace IM p →L[ℝ] E from mfderiv IM IM (extChartAt IM x) p).toLinearMap.dualMap
      (∑ i, ι ℝ (ε i).toLinearMap *
        ι ℝ (fderiv ℝ
          (fun q : E => (w ((extChartAt IM x).symm q)).comp
            (show E →L[ℝ] TangentSpace IM ((extChartAt IM x).symm q) from
              mfderiv IM IM (extChartAt IM x).symm q))
          (extChartAt IM x p) (e i)).toLinearMap) :=
  ⟨dOneNativeAt_degree M w p, dOneNativeAt_any_chart M e ε he w p x hx hw⟩

#print axioms two_vector_pairing_injective
#print axioms literal_exterior_at_chart
end CannasHarness.HW23.RawNativeChart

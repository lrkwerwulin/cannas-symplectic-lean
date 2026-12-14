import CannasHarness.HW23NativeTangentOneExterior
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The frame is now constructed from the model's actual finite basis;
the public pointwise construction requires no supplied frame. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
open scoped BigOperators Manifold
namespace CannasHarness.HW23
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def modelFrame : Fin (Module.finrank ℝ E) → E :=
  Module.finBasis ℝ E

def modelCoframe (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ⟨(Module.finBasis ℝ E).coord i, ((Module.finBasis ℝ E).coord i).continuous_of_finiteDimensional⟩

theorem modelCoframe_resolution (v : E) : ∑ i, modelCoframe i v • modelFrame i = v :=
  (Module.finBasis ℝ E).sum_repr v

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 2 M]
local notation "IM" => 𝓘(ℝ,E)

def dOneNativeAt (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) (p : M) :
    EA (Module.Dual ℝ (TangentSpace IM p)) :=
  dOneAtChart M modelFrame modelCoframe p p w

omit [IsManifold IM 2 M] in
theorem dOneNativeAt_degree (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) (p : M) :
    dOneNativeAt M w p ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TangentSpace IM p)) :=
  dOneAtChart_degree M modelFrame modelCoframe p p w

theorem dOneNativeAt_any_chart {J : Type*} [Fintype J]
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) (p x : M) (hx : p ∈ (extChartAt IM x).source)
    (hw : DifferentiableAt ℝ (chartCovector M x w) (extChartAt IM x p)) :
    dOneNativeAt M w p = dOneAtChart M e ε x p w :=
  dOneAtChart_independent M modelFrame modelCoframe modelCoframe_resolution e ε he
    p x p (mem_extChartAt_source p) hx w hw

#print axioms modelCoframe_resolution
#print axioms dOneNativeAt_degree
#print axioms dOneNativeAt_any_chart

end CannasHarness.HW23

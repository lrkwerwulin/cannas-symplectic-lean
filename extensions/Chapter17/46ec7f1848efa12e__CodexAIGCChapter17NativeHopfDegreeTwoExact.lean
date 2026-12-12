import CannasHarness.CodexAIGCChapter17NativeCircleSphereExact
import CannasHarness.CodexAIGCChapter17NativeHopfSmoothProduct

/-! Real degree-two exactness on the literal scalar Hopf quotient, frozen
Chapter 17 PDF 110 b014, via the actual checked standard smooth product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module IsManifold TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17Hopf
open Ch17Sphere Ch30CartanPrincipal Ch30NativeMoser

local notation "IPS" => 𝓘(ℝ,V 1 × V 3)

local instance hopfOriginalChart : ChartedSpace C2 HopfSurface := hopfComplexChartedSpace
local instance hopfOriginalManifold : IsManifold IR ∞ HopfSurface := hopfUnderlyingRealManifold
local instance hopfSphereDim : Fact (finrank ℝ C2 = 3+1) := ⟨ambient_finrank_real⟩

local instance sphereCircleChart : ChartedSpace (V 1 × V 3) (Circle × Sphere3) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 1) (V 3)) (Circle × Sphere3))
local instance sphereCircleManifold : IsManifold IPS ∞ (Circle × Sphere3) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,V 1)) (I' := 𝓘(ℝ,V 3)) Circle Sphere3

private def hopfProductNormed : HopfSurface ≃ₘ⟮IR,IPS⟯ (Circle × Sphere3) := by
  rw [modelWithCornersSelf_prod]
  exact hopfToCircleSphereDiffeomorph

/-- Exactness on the original, not merely homeomorphic, Hopf carrier. -/
theorem hopf_closed_two_has_primitive (A : Form C2 HopfSurface 2)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form C2 HopfSurface 1, B.IsSmooth ∧ B.exteriorDerivative = A :=
  closed_primitive_of_diffeo hopfProductNormed
    (circleSphere_closed_two_has_primitive (logRadial witness).1) A hA hc

end CannasHarness.Smooth.Ch17Hopf

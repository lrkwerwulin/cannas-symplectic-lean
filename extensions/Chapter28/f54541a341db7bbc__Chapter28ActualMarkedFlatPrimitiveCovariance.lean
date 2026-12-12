import CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
import CannasHarness.Chapter30ActualNativeRelativePrimitiveCovariance
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive

variable {D Y L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
variable (A : Opens Y)
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,D×Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance covProductChart : ChartedSpace (D×Y) M := prodChartedSpace D L Y A
local instance covProductSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- The actual selected primitive respects every original action
element that acts by marked left translation and a transverse linear
map, provided the closed difference tensor is originally preserved.
The primitive is not averaged and covariance is not an input. -/
theorem actualMarkedRelativePrimitive_covariant
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (δ : Form (D×Y) M 2) (hδ : δ.IsSmooth)
    (l : L)(T : Y→L[ℝ]Y)(hT : MapsTo T A A)
    (hInv : Form.pullback (E:=D×Y) (F:=D×Y) (actualMarkedOpenLinearAction A l T hT) δ=δ) :
    Form.pullback (E:=D×Y) (F:=D×Y) (actualMarkedOpenLinearAction A l T hT) (actualMarkedRelativePrimitive A z δ)=
      actualMarkedRelativePrimitive A z δ := by
  let H : M×ℝ→M := actualMarkedFlatRadial A z
  let g : M→M := actualMarkedOpenLinearAction A l T hT
  have hh : ContMDiff ((IE).prod IR) IE ∞ H :=
    actualMarkedFlatRelative_native_smooth_homotopy A hA z hz
  have hg : ContMDiff IE IE ∞ g := by
    rw [modelWithCornersSelf_prod]
    exact actualMarkedOpenLinearAction_contMDiff A z l T hT
  have he (q : M)(t : ℝ) : H (g q,t)=g (H (q,t)) :=
    actualMarkedFlatRadial_commutes A hA z hz l T hT q t
  exact actual_native_global_homotopy_primitive_covariant H hh δ hδ g hg he hInv

end CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance

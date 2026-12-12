import CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
import CannasHarness.Chapter30ActualNativeGlobalHomotopyEndpoint
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy

variable {D Y L : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace L] [ChartedSpace D L]
local notation "IL" => 𝓘(ℝ,D)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,D×Y)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (A : Opens Y)
local notation "M" => (L×A)
local instance radialProductChart : ChartedSpace (D×Y) M := prodChartedSpace D L Y A

/-- Actual intrinsic interval integral of the true flat radial
homotopy, on the exact native product atlas. -/
def actualMarkedRelativePrimitive (z : A) (δ : Form (D×Y) M 2) : Form (D×Y) M 1 :=
  actualNativeGlobalHomotopyPrimitive (k:=1) (actualMarkedFlatRadial A z) δ

theorem actualMarkedFlatRelative_native_smooth_homotopy (hA : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0) : ContMDiff ((IE).prod IR) IE ∞ (actualMarkedFlatRadial (L:=L) A z) := by
  rw [modelWithCornersSelf_prod]
  exact actualMarkedFlatRadial_contMDiff A hA z hz

variable [IsManifold 𝓘(ℝ,D) ∞ L] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Y]
local instance radialProductIsManifold : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IL) (I':=IY) (n:=∞) L A

/-- The actual relative primitive is smooth, differentiates to δ
exactly, and vanishes as a whole one-form at every original marked
zero-orbit point. There is no supplied primitive or endpoint
witness: the actual flat radial retraction gives the endpoint. -/
theorem actualMarkedRelativePrimitive_exact
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (δ : Form (D×Y) M 2) (hδ : δ.IsSmooth) (hcδ : δ.IsClosed)
    (hzero : ∀ l : L,δ (l,z)=0) :
    let α := actualMarkedRelativePrimitive A z δ
    α.IsSmooth ∧ Form.exteriorDerivative α=δ ∧ ∀ l : L,α (l,z)=0 := by
  let H : M×ℝ→M := actualMarkedFlatRadial A z
  have hh : ContMDiff ((IE).prod IR) IE ∞ H :=
    actualMarkedFlatRelative_native_smooth_homotopy A hA z hz
  have h₁ (p : M) : H (p,1)=p := actualMarkedFlatRadial_at_one A z p
  have h₀ : Form.pullback (E:=D×Y) (F:=D×Y) (fun p : M↦H (p,0)) δ=0 := by
    funext p
    change (δ (H (p,0))).compContinuousLinearMap
      (mfderiv IE IE (fun p : M↦H (p,0)) p)=0
    have he : H (p,0)=(p.1,z) := actualMarkedFlatRadial_at_zero A z hz p
    rw [he,hzero]
    rfl
  refine ⟨actual_native_global_homotopy_primitive_smooth H δ hh hδ,
    actual_native_global_homotopy_primitive_exterior H hh δ hδ hcδ h₁ h₀,?_⟩
  intro l
  exact actual_native_global_homotopy_fixed_integral_zero H hh δ (l,z)
    (actualMarkedFlatRadial_fixed_zero A z hz l)

end CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive

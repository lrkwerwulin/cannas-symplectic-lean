import CannasHarness.Chapter30ActualFlatCircleRelativePrimitive
import CannasHarness.Chapter30ActualNativeRelativePrimitiveCovariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {δ : ℝ} {F Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IP" => ModelWithCorners.prod IH IR
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) primitiveRawProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance primitiveRawProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Full native relative differential and ambient zero fibre, not
only pointwise scalar integrals or tangential vanishing. Checks
true horizontal contraction on the entire original product. -/
theorem raw_actual_native_relative_primitive_closed_horizontal_zero
    (η : Form (F×ℝ) N 2) (hη : η.IsSmooth) (hcη : η.IsClosed)
    (t₀ : nativeMomentInterval δ) (h0 : t₀.val=0)
    (hZero : ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0)
    (X : Z→F) (hHor : ∀ (p : N) (v : F×ℝ), Form.eval₂ η p (X p.1,0) v=0) :
    ∃ α : Form (F×ℝ) N 1, α.IsSmooth ∧ Form.exteriorDerivative α=η ∧
      (∀ z, α (z,t₀)=0) ∧ ∀ p : N, Form.eval₁ α p (X p.1,0)=0 := by
  obtain ⟨hs,hd,hz⟩ := actual_native_flat_circle_relative_primitive_exact η hη hcη t₀ h0 hZero
  exact ⟨actualNativeFlatCircleRelativePrimitive η,hs,hd,hz,
    actual_native_flat_circle_relative_primitive_horizontal η hη X hHor⟩

/-- The actual native primitive, not an assumed invariant candidate,
is invariant under any genuinely commuting form-preserving smooth
map on the original product. -/
theorem raw_actual_native_relative_primitive_covariance
    (η : Form (F×ℝ) N 2) (hη : η.IsSmooth)
    (a : N→N) (ha : ContMDiff IH IH ∞ a)
    (hA : Form.pullback a η=η)
    (hEq : ∀ p r, actualNativeFlatCircleRadial (a p,r)=a (actualNativeFlatCircleRadial (p,r))) :
    Form.pullback a (actualNativeFlatCircleRelativePrimitive η)=
      actualNativeFlatCircleRelativePrimitive η :=
  actual_native_global_homotopy_primitive_covariant actualNativeFlatCircleRadial
    actual_native_flat_circle_radial_smooth η hη a ha hEq hA

#print axioms raw_actual_native_relative_primitive_closed_horizontal_zero
#print axioms raw_actual_native_relative_primitive_covariance
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

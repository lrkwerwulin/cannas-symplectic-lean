import CannasHarness.Chapter25NativeConnectionChartAdapter
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch25NativeDirectSum
namespace Ch25ConnectionChartRAW
variable {E M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Tan" => TangentSpace IM
local instance tangentModelNormedAdd (z : M) : NormedAddCommGroup (Tan z) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance tangentModelNormedSpace (z : M) : NormedSpace ℝ (Tan z) :=
  ‹NormedSpace ℝ E›
local notation "TwoS" => (NativeTwoSectionOnTangent (E:=E) (M:=M) (W:=W))
local notation "H₀" => (fun z : M => (0 : Tan z →L[ℝ] Tan z))
local notation "P₁" => (fun z : M => horizontalComplement (H₀ z))
/-- The zero horizontal field gives the whole tangent as vertical and retains
the entire original smooth two-form in that component. -/
theorem zero_horizontal_legacy_chart_makes_full_smooth_vertical
    (a : TwoS) (ha : nativeSmoothTwoSection a) :
    nativeSmoothTwoSection (nativeIntrinsicVertTwoField P₁ a) ∧
    (∀ z, nativeIntrinsicVertTwoField P₁ a z = a z) := by
  have h0 (x : M) : ContDiffOn ℝ ∞ (nativeCh25MfderivChart H₀ x) (chartAt E x).target := by
    apply (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr
    intro q _
    simp [nativeCh25MfderivChart]
  have hp := native_smooth_complement_from_ch25_mfderiv H₀ h0
  refine ⟨(native_intrinsic_component_fields_smooth P₁ a hp ha).1, ?_⟩
  intro z
  unfold nativeIntrinsicVertTwoField vertTwoProjection horizontalComplement
  simp only [sub_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl
#print axioms zero_horizontal_legacy_chart_makes_full_smooth_vertical
end Ch25ConnectionChartRAW

import CannasHarness.Chapter25NativeGlobalSmoothTwoFormSplitting

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch25NativeDirectSum
namespace RecoveredCh25GlobalRAW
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
local notation "P₀" => (fun z : M => (0 : Tan z →L[ℝ] Tan z))

theorem actual_zero_vertical_projector_leaves_whole_smooth_form_horizontal
    (a : TwoS) (ha : nativeSmoothTwoSection a) :
    nativeSmoothTwoSection (nativeIntrinsicHorizTwoField P₀ a) ∧
    (∀ z, nativeIntrinsicVertTwoField P₀ a z = 0) ∧
    (∀ z, nativeIntrinsicMixedTwoField P₀ a z = 0) ∧
    (∀ z, nativeIntrinsicHorizTwoField P₀ a z = a z) := by
  have hp : nativeSmoothTangentProjection P₀ := by
    intro x
    apply (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr
    intro q _
    simp [nativePreferredChartProjField, nativeInChartProjection]
  have hv (z : M) : nativeIntrinsicVertTwoField P₀ a z = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    change a z (fun i => (0 : Tan z →L[ℝ] Tan z) (v i)) = 0
    exact (a z).map_coord_zero (0 : Fin 2) rfl
  have hh (z : M) : nativeIntrinsicHorizTwoField P₀ a z = a z := by
    unfold nativeIntrinsicHorizTwoField horizTwoProjection horizontalComplement
    rw [sub_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  refine ⟨(native_intrinsic_component_fields_smooth P₀ a hp ha).2.2, hv, ?_, hh⟩
  intro z
  change a z - nativeIntrinsicVertTwoField P₀ a z - nativeIntrinsicHorizTwoField P₀ a z = 0
  rw [hv,hh,sub_zero,sub_self]

#print axioms actual_zero_vertical_projector_leaves_whole_smooth_form_horizontal
end RecoveredCh25GlobalRAW

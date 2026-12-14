import CannasHarness.Chapter11ActualS3RadialTwoPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000

noncomputable section
namespace ActualCannasCh11P65RadialTwoFormRAW
open CannasHarness.Smooth.Ch11ActualRadialMesh
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3RadialTwo
open Set Filter
open scoped ContDiff Topology BigOperators

theorem exact_common_refinement (g : ℝ → ℝ) (N M : ℕ) (hM : 0 < M) :
    meshAverage g (N*M) - meshAverage g N =
      meshWidth (N*M) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
        (g (meshPoint (N*M) (i*M+j)) - g (meshPoint N i)) :=
  actual_mesh_refinement_sub_eq hM g

theorem exact_smoothed_joint_means (G : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (h : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (jointMeshLimit G) :=
  actual_joint_mesh_limit_smooth h

theorem exact_true_radial_signed_endpoint (Ω : X → AltTwo)
    (hΩ : ContDiff ℝ ∞ Ω)
    (hcl : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω x) = 0)
    (p x : X) (t : ℝ) :
    actualCoordinateExterior (fun y => radialTwoIntegrand Ω p (y,t)) x =
      (2*t) • Ω (p+t • (x-p)) + t^2 • fderiv ℝ Ω (p+t • (x-p)) (x-p) :=
  actual_radial_two_signed_spatial_exterior hΩ hcl p x t

theorem exact_cannas_p65_local_primitive_both_chart_models
    (Ω₁ Ω₂ : X → AltTwo)
    (h₁ : ContDiff ℝ ∞ Ω₁) (h₂ : ContDiff ℝ ∞ Ω₂)
    (hc₁ : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₁ x) = 0)
    (hc₂ : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₂ x) = 0) :
    ∃ A B : X → Cov, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ x, actualCoordinateExterior A x = Ω₁ x) ∧
      (∀ y, actualCoordinateExterior B y = Ω₂ y) := by
  obtain ⟨A,hA,hA'⟩ :=
    actual_closed_two_form_on_stereographic_three_space_has_smooth_primitive h₁ hc₁
  obtain ⟨B,hB,hB'⟩ :=
    actual_closed_two_form_on_stereographic_three_space_has_smooth_primitive h₂ hc₂
  exact ⟨A,B,hA,hB,hA',hB'⟩

#print axioms exact_common_refinement
#print axioms exact_smoothed_joint_means
#print axioms exact_true_radial_signed_endpoint
#print axioms exact_cannas_p65_local_primitive_both_chart_models
end ActualCannasCh11P65RadialTwoFormRAW

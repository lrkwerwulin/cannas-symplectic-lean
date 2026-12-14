import CannasHarness.Chapter17ActualRiemannSurfaceAreaKahler

/-! Independent interface audit: genuine one-complex-dimensional analytic
atlas, literal real derivative slots, and the identical supplied two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

noncomputable section
open Set
open scoped Manifold ContDiff Topology ComplexConjugate
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
local notation "IR" => 𝓘(ℝ,ℂ)

theorem audit_literal_real_two_dimensional_closedness_and_nondegeneracy
    [IsManifold 𝓘(ℂ,ℂ) ω M]
    (A : (p : M) → TangentSpace IR p →L[ℝ] TangentSpace IR p →L[ℝ] ℝ)
    (hskew : ∀ p u v, A p u v = -A p v u)
    (hsm : ∀ a, ContDiffOn ℝ ∞ (nativeChartPairing A a) (chartAt ℂ a).target)
    (hne : ∀ p, A p ≠ 0) :
    IsManifold IR ∞ M ∧
    (∀ a z, z ∈ (chartAt ℂ a).target → ∀ u v w,
      let B := nativeChartPairing A a
      fderiv ℝ B z u v w - fderiv ℝ B z v u w + fderiv ℝ B z w u v = 0) ∧
    (∀ p (u : TangentSpace IR p), A p u u = 0) ∧
    (∀ p (u : TangentSpace IR p), (∀ v : TangentSpace IR p, A p u v = 0) → u = 0) :=
  nativeRiemannSurface_area_symplectic A hskew hsm hne

theorem audit_actual_complex_chart_overlap_preserves_orientation [IsManifold 𝓘(ℂ,ℂ) ω M]
    (a b : M) (z : ℂ) (hz : z ∈ (chartAt ℂ a).target)
    (hb : (chartAt ℂ a).symm z ∈ (chartAt ℂ b).source) :
    let D := fderiv ℝ ((chartAt ℂ a).symm.trans (chartAt ℂ b)) z
    0 < (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re :=
  nativeSurface_chartTransition_positive a b z hz hb

theorem audit_given_positive_area_is_original_kahler_and_original_hermitian
    [IsManifold 𝓘(ℂ,ℂ) ω M]
    (A : (p : M) → TangentSpace IR p →L[ℝ] TangentSpace IR p →L[ℝ] ℝ)
    (hskew : ∀ p u v, A p u v = -A p v u)
    (hsm : ∀ a, ContDiffOn ℝ ∞ (nativeChartPairing A a) (chartAt ℂ a).target)
    (hpos : ∀ a z, z ∈ (chartAt ℂ a).target →
      0 < nativeChartPairing A a z 1 Complex.I) :
    ∃ K : NativeKahlerTensor ℂ M, K.omega = A ∧
      ∀ p (u v : ℂ), K.hermitian p u v = (A p (1 : ℂ) Complex.I : ℂ) * (conj u * v) :=
  ⟨nativeRiemannSurfaceAreaKahler A hskew hsm hpos, rfl,
    nativeRiemannSurfaceAreaKahler_hermitian A hskew hsm hpos⟩

#print axioms audit_literal_real_two_dimensional_closedness_and_nondegeneracy
#print axioms audit_actual_complex_chart_overlap_preserves_orientation
#print axioms audit_given_positive_area_is_original_kahler_and_original_hermitian

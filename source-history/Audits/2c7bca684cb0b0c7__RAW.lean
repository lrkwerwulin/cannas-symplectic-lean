import CannasHarness.Chapter26ActualHW20GlobalCPReductionActions

/-! An independent check of the printed HW20(3) on the original native
projectivization, the two literal groups and the explicit global formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Smooth.Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Unitary
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

theorem rawOriginalHW20_3_unitary (n : ℕ) :
    let N := Fin (n+1)
    let E := EuclideanSpace ℂ N
    let M := Matrix N N ℂ
    let U := Matrix.unitaryGroup N ℂ
    let K := UnitaryModel N
    IsMomentMap (hw20OriginalCPUnitaryAction n) (hw20OriginalFubiniStudy n)
      (hw20OriginalCPUnitaryMoment n) ∧
    (hw20OriginalCPUnitaryAction n).IsHamiltonian (hw20OriginalFubiniStudy n) ∧
    (∀ (g : U) (z : E), z ≠ 0 →
      (hw20OriginalCPUnitaryAction n).action g (hw20CPProjection n z) =
        hw20CPProjection n (WithLp.toLp 2 ((g:M) *ᵥ WithLp.ofLp z))) ∧
    (∀ (z : E), z ≠ 0 →
      (hw20OriginalCPUnitaryMomentMatrix n (hw20CPProjection n z) : M) =
        (-(Complex.I / 2) / ((‖z‖ ^ 2 : ℝ) : ℂ)) •
          Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))) ∧
    (∀ (p : HW20NativeCP n) (X : K),
      (Matrix.trace ((hw20OriginalCPUnitaryMomentMatrix n p : M)ᴴ * (X:M))).re =
        hw20OriginalCPUnitaryMoment n p X) := by
  refine ⟨hw20OriginalCPUnitaryMoment_isMomentMap n,hw20OriginalCPUnitary_isHamiltonian n,
    ?_,?_,?_⟩
  · exact fun g z hz => hw20OriginalCPUnitaryAction_on_ray g z hz
  · exact fun z hz => hw20OriginalCPUnitaryMomentMatrix_formula z hz
  · exact fun p X => hw20OriginalCPUnitaryMomentMatrix_trace p X

theorem rawOriginalHW20_3_torus (n : ℕ) :
    let N := Fin (n+1)
    let E := EuclideanSpace ℂ N
    IsMomentMap (hw20OriginalCPTorusAction n) (hw20OriginalFubiniStudy n)
      (hw20OriginalCPTorusMoment n) ∧
    (hw20OriginalCPTorusAction n).IsHamiltonian (hw20OriginalFubiniStudy n) ∧
    (∀ (g : N → Circle) (z : E), z ≠ 0 →
      (hw20OriginalCPTorusAction n).action g (hw20CPProjection n z) =
        hw20CPProjection n (WithLp.toLp 2 (fun j : N => (g j : ℂ) * z j))) ∧
    (∀ (z : E), z ≠ 0 → ∀ a : N → ℝ,
      hw20OriginalCPTorusMoment n (hw20CPProjection n z) (actualNativeRadianTangent a) =
        ∑ j : N, (-(1/2 : ℝ) * Complex.normSq (z j) / ‖z‖ ^ 2) * a j) := by
  refine ⟨hw20OriginalCPTorusMoment_isMomentMap n,hw20OriginalCPTorus_isHamiltonian n,
    ?_,fun z hz a => hw20OriginalCPTorusMoment_radian_formula z hz a⟩
  intro g z hz
  rw [hw20OriginalCPTorusAction_on_ray g z hz]
  apply congrArg (hw20CPProjection n)
  apply WithLp.ofLp_injective
  funext j
  exact hw20TorusDiagonalLinear_apply g z j

#print axioms rawOriginalHW20_3_unitary
#print axioms rawOriginalHW20_3_torus

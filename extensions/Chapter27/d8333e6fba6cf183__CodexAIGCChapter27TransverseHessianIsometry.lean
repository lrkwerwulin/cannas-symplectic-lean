import CannasHarness.CodexAIGCChapter27HessianComplementEquiv
import CannasHarness.CodexAIGCChapter27HessianComplementForm
import CannasHarness.CodexAIGCChapter27HorizontalKernel
import CannasHarness.CodexAIGCChapter27HorizontalKernelEquality
import CannasHarness.CodexAIGCChapter27CriticalHessianTransport
import CannasHarness.CodexAIGCChapter27CoordinateNormalHessian

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27TransverseHessianIsometry
open Ch27SymmetricDualForms Ch27CoordinateNormalDerivatives Ch27CoordinateNormalHessian
open Ch27HorizontalKernel Ch27HorizontalKernelEquality Ch27CriticalHessianTransport
open Ch27HessianComplementEquiv Ch27HessianComplementForm
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ X]

/-- The actual normal-coordinate Hessian is isometric to the restriction
to any old complementary subspace of the same ambient Hessian kernel. -/
theorem exists_normalHessian_complement_equiv
    (f : X → ℝ) (g : E × V → X) (u : E)
    (hg : ContDiffAt ℝ 2 g (u,0)) (hf : ContDiffAt ℝ 2 f (g (u,0)))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (g (b,0)) = 0)
    (D : (E × V) ≃L[ℝ] X) (hD : ∀ z, D z = fderiv ℝ g (u,0) z)
    (hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ f) (g (u,0))).toLinearMap)
      = Module.finrank ℝ E)
    (W : Submodule ℝ X)
    (hWK : IsCompl W (LinearMap.ker (fderiv ℝ (fderiv ℝ f) (g (u,0))).toLinearMap)) :
    ∃ T : V ≃ₗ[ℝ] W, ∀ v w,
      (normalHessian (f ∘ g) (u,0) : Form V) v w =
      fderiv ℝ (fderiv ℝ f) (g (u,0)) (T v : X) (T w : X) := by
  have hg₁ := hg.differentiableAt (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh : ContDiffAt ℝ 2 (f ∘ g) (u,0) := hf.comp _ hg
  have hgs : ∀ᶠ x in 𝓝 (u,0), DifferentiableAt ℝ g x :=
    (hg.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hfs : ∀ᶠ x in 𝓝 (u,0), DifferentiableAt ℝ f (g x) :=
    hg₁.continuousAt.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt (by norm_num))
  let B : Form X := fderiv ℝ (fderiv ℝ f) (g (u,0))
  let K := LinearMap.ker B.toLinearMap
  have hk := horizontal_eq_kernel B D
    (fun b ↦ by rw [hD]; exact horizontal_image_annihilated f g u hg₁ hf₂ hc b) hdim
  have hK : ∀ x : X, x ∈ K ↔ ∃ a : E, D (a,0) = x := hk
  have hs : IsSymmSndFDerivAt ℝ f (g (u,0)) :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  let T := verticalProjectionEquiv D W K hWK hK
  refine ⟨T, fun v w ↦ ?_⟩
  rw [coe_normalHessian hh, normalBilinear_apply,
    fderiv_fderiv_comp_apply_of_critical f g (u,0) hgs hfs hg₂ hf₂ hc.self_of_nhds]
  change B (fderiv ℝ g (u,0) (0,v)) (fderiv ℝ g (u,0) (0,w)) =
    B (W.projection K hWK (D (0,v))) (W.projection K hWK (D (0,w)))
  rw [← hD (0,v), ← hD (0,w)]
  exact (projection_preserves_form B (fun a b ↦ hs a b) W hWK _ _).symm

end CannasHarness.Smooth.Ch27TransverseHessianIsometry

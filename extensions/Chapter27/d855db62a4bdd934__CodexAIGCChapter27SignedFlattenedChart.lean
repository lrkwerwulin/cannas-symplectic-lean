import CannasHarness.CodexAIGCChapter27FlattenedNormalForm
import CannasHarness.CodexAIGCChapter27TransverseHessianIsometry
import CannasHarness.CodexAIGCChapter27SignedChartTransfer

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27SignedFlattenedChart
open Ch27FlattenedNormalForm Ch27CoordinateNormalHessian Ch27SymmetricDualForms
open Ch27ChartDerivativeEquivalence Ch27TransverseHessianIsometry
open Ch27AnchoredFiniteChart Ch27SignedChartTransfer
variable {X E V P N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Transport the signed blocks of an explicitly given old transverse model
to an actual centered topological chart from the smooth flattening. -/
theorem exists_signed_normal_form_of_flattening
    (f : X → ℝ) (k : OpenPartialHomeomorph X (E × V))
    {x : X} (hx : x ∈ k.source) {u : E} (hu : k x = (u,0))
    (hf : ContDiffAt ℝ 3 f x) (hk : DifferentiableAt ℝ k x)
    (hi : ContDiffAt ℝ 3 k.symm (u,0))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (k.symm (b,0)) = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ f) x).toLinearMap)
       = Module.finrank ℝ E)
    (W : Submodule ℝ X)
    (hW : IsCompl W (LinearMap.ker (fderiv ℝ (fderiv ℝ f) x).toLinearMap))
    (S : W ≃L[ℝ] (P × N))
    (hsign : ∀ w : W, (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ f) x w w = signedHeight (S w)) :
    ∃ a : OpenPartialHomeomorph X (E × (P × N)),
      x ∈ a.source ∧ (u,0) ∈ a.target ∧ a x = (u,0) ∧ a.symm (u,0) = x ∧
        (∀ y ∈ a.target, f (a.symm y) - f x = signedHeight y.2) := by
  have hix : k.symm (u,0) = x := by rw [← hu]; exact k.left_inv hx
  have hf' : ContDiffAt ℝ 3 f (k.symm (u,0)) := by rw [hix]; exact hf
  have hd : DifferentiableAt ℝ k.symm (k x) := by rw [hu]; exact hi.differentiableAt (by norm_num)
  let D := inverseChartDerivative k hx hk hd
  have hD : ∀ z, D z = fderiv ℝ k.symm (u,0) z := by
    intro z
    rw [← hu]
    rfl
  obtain ⟨T,hT⟩ := exists_normalHessian_complement_equiv f k.symm u
    (hi.of_le (by norm_num)) (hf'.of_le (by norm_num)) hc D hD
    (by rw [hix]; exact hdim) W (by rw [hix]; exact hW)
  obtain ⟨a,ha,_,haz,_,hheight⟩ := exists_normal_form_of_flattening f k hx hu hf hk hi hc hdim
  have ht : ∀ v, halfQuadratic (normalHessian (f ∘ k.symm) (u,0) : Form V) v =
      (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ f) x (T v) (T v) := by
    intro v
    rw [halfQuadratic, hT v v, hix]
  obtain ⟨b,_,hbs,hbt,hbz,hbi,hbh⟩ := transfer_signed_height f x u _ _ T S ht hsign a ha haz hheight
  exact ⟨b,hbs,hbt,hbz,hbi,hbh⟩

end CannasHarness.Smooth.Ch27SignedFlattenedChart

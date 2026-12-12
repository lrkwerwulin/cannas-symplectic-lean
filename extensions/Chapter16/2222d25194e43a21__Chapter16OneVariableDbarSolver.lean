import CannasHarness.Chapter16CauchyFundamental
import CannasHarness.Chapter16LocalizedCauchyData

/-! A genuine one-complex-variable smooth scalar bar-partial solver,
with arbitrary real smooth data, compact/global and arbitrary local scope.
This is an analytic prerequisite, not all-dimensional Cannas16.5. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16OneVariableDbarSolver
open Ch16CauchyKernel Ch16CauchyTransformSmooth Ch16CauchyFundamental
open Ch16LocalizedCauchyData

private theorem dbar_reflected_translate (a : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (z w : ℂ) :
    dbarScalar (fun x : ℂ => a (z-x)) w = - dbarScalar a (z-w) := by
  have hh := (ha.differentiable (by simp) (z-w)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_sub z)
  have hD : fderiv ℝ (fun x : ℂ => a (z-x)) w =
      (fderiv ℝ a (z-w)).comp (-ContinuousLinearMap.id ℝ ℂ) := hh.fderiv
  unfold dbarScalar
  rw [hD,dbarDerivative_apply,dbarDerivative_apply]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,
    ContinuousLinearMap.id_apply,map_neg]
  ring

/-- The actual normalized convolution is a left inverse on true
bar-partial derivatives of compact smooth data. -/
theorem transform_of_dbar (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    cauchyTransform (dbarScalar a) z = a z := by
  let b (w : ℂ) := a (z-w)
  have hbK : HasCompactSupport b := hc.comp_isClosedEmbedding (Homeomorph.subLeft z).isClosedEmbedding
  have hb : ContDiff ℝ ∞ b := ha.comp (contDiff_const.sub contDiff_id)
  have hf := fundamental_test_identity b hbK hb
  change -(∫ w : ℂ, cauchyKernel w * dbarScalar b w) = a (z-0) at hf
  rw [sub_zero] at hf
  calc
    cauchyTransform (dbarScalar a) z = -(∫ w : ℂ, cauchyKernel w * dbarScalar b w) := by
      change (∫ w : ℂ, cauchyKernel w * dbarScalar a (z-w)) = _
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with w
      rw [dbar_reflected_translate a ha z w]
      ring
    _ = a z := hf

/-- The actual smooth scalar right inverse on the complex plane for
real-smooth compact data. Both singular mass and regularity are proved. -/
theorem dbar_transform_eq (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    dbarScalar (cauchyTransform a) z = a z := by
  rw [transform_dbar_transfer a hc ha z,transform_of_dbar a hc ha z]

/-- Every original local C∞ scalar datum in one complex variable has
an actual C∞ solution near the specified point. No support, extension,
fundamental-solution, or supplied-solution premise remains. -/
theorem local_scalar_dbar_solution (a : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ dbarScalar u =ᶠ[𝓝 z₀] a := by
  obtain ⟨b,hb,hbK,hNear,hTb⟩ := local_compact_data a hU ha z₀ hz₀
  refine ⟨cauchyTransform b,hTb,?_⟩
  filter_upwards [hNear] with z hz
  rw [dbar_transform_eq b hbK hb z,hz]

/-- Arbitrary real parameter families admit jointly C∞ local solutions.
This does not assert preservation of holomorphic parameter dependence. -/
theorem local_parameter_scalar_dbar_solution {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : P → ℂ → ℂ) {S : Set P} {U : Set ℂ} (hS : IsOpen S) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ (fun q : P × ℂ => a q.1 q.2) (S ×ˢ U))
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ u : P → ℂ → ℂ,
      ContDiffOn ℝ ∞ (fun q : P × ℂ => u q.1 q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S, dbarScalar (u p) =ᶠ[𝓝 z₀] a p := by
  obtain ⟨K,b,hK,hSupport,hNear,hb,hTb⟩ :=
    local_parameter_compact_data a hS hU ha z₀ hz₀
  refine ⟨fun p => cauchyTransform (b p),hTb,?_⟩
  intro p hp
  have hbc : HasCompactSupport (b p) := HasCompactSupport.intro hK (fun z hz => hSupport p z hp hz)
  have hbs : ContDiff ℝ ∞ (b p) := by
    rw [← contDiffOn_univ]
    exact hb.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨hp,mem_univ z⟩)
  filter_upwards [hNear p] with z hz
  rw [dbar_transform_eq (b p) hbc hbs z,hz]

#print axioms transform_of_dbar
#print axioms dbar_transform_eq
#print axioms local_scalar_dbar_solution
#print axioms local_parameter_scalar_dbar_solution
end CannasHarness.Smooth.Ch16OneVariableDbarSolver

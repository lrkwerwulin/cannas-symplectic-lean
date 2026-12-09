import CannasHarness.CodexAIGCChapter27SmoothParameterIntegral

/-! The genuine normal Hessian average is smooth on any open patch whose
normal segments stay in the original smooth domain. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup
open Set
open scoped ContDiff Interval Topology

namespace CannasHarness.Smooth.Ch27SmoothNormalCoefficient
open Ch27NormalCoefficient Ch27FlatNormalRays Ch27SmoothParameterIntegral
universe u
variable {K N : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

private def restrictBilinearNormal :
    ((K × N) →L[ℝ] (K × N) →L[ℝ] ℝ) →L[ℝ] N →L[ℝ] N →L[ℝ] ℝ :=
  let j := ContinuousLinearMap.inr ℝ K N
  let P₁ := (ContinuousLinearMap.compL ℝ N (K × N) ((K × N) →L[ℝ] ℝ)).flip j
  let P₂ := (ContinuousLinearMap.flipₗᵢ ℝ N (K × N) ℝ).toLinearIsometry.toContinuousLinearMap
  let P₃ := (ContinuousLinearMap.compL ℝ N (K × N) (N →L[ℝ] ℝ)).flip j
  let P₄ := (ContinuousLinearMap.flipₗᵢ ℝ N N ℝ).toLinearIsometry.toContinuousLinearMap
  P₄.comp (P₃.comp (P₂.comp P₁))

theorem normalBilinearCoefficient_contDiffOn [ProperSpace (K × N)]
    (f : K × N → ℝ) (s U : Set (K × N)) (hs : IsOpen s) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f s)
    (hseg : ∀ p ∈ U, MapsTo (normalRay p.1 p.2) (uIcc (0 : ℝ) 1) s) :
    ContDiffOn ℝ ∞ (fun p : K × N ↦ normalBilinearCoefficient f p.1 p.2) U := by
  let ray : (K × N) × ℝ → K × N := fun p ↦ normalRay p.1.1 p.1.2 p.2
  let V := ray ⁻¹' s
  have hRay : ContDiff ℝ ∞ ray := by
    unfold ray normalRay
    fun_prop
  have hV : IsOpen V := hs.preimage hRay.continuous
  have hUV : U ×ˢ uIcc (0 : ℝ) 1 ⊆ V :=
    fun p hp ↦ hseg p.1 hp.1 hp.2
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hf).2
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hD).2
  have hWeight : ContDiff ℝ ∞ (fun p : (K × N) × ℝ ↦ 1 - p.2) := by fun_prop
  let F : (K × N) × ℝ → (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ :=
    fun p ↦ weightedRayHessian f p.1.1 p.1.2 p.2
  letI : NormedAddCommGroup ((K × N) →L[ℝ] (K × N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((K × N) →L[ℝ] (K × N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hF : ContDiffOn ℝ ∞ F V :=
    hWeight.contDiffOn.smul (hDD.comp hRay.contDiffOn (fun _ hp ↦ hp))
  have hi := parameterIntegral_contDiffOn F U hU V hV 0 1 hUV hF
  have hP : ContDiff ℝ ∞ (restrictBilinearNormal (K := K) (N := N) :
      ((K × N) →L[ℝ] (K × N) →L[ℝ] ℝ) → (N →L[ℝ] N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact hP.comp_contDiffOn hi

end CannasHarness.Smooth.Ch27SmoothNormalCoefficient

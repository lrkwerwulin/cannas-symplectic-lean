import NativeDHSmoothParameterIntegral

/-! Actual arbitrary finite order and smooth regularity of parameter
integrals on the closed unit interval. Each induction step differentiates
only in the free spatial variable, with the full operator-valued spatial
derivative as the new integrand. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
noncomputable section
open Set MeasureTheory ContinuousLinearMap NativeDHSmoothParameterIntegral
open scoped ContDiff Interval
namespace NativeDHSmoothParameterHigher

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A jointly Cⁿ integrand on the actual spatial patch × unit interval has
a Cⁿ parameter integral, even without any information outside that strip. -/
theorem contDiffOn_nat_parameter_integral {U : Set E} (hU : IsOpen U) :
    ∀ (n : ℕ) {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E × ℝ → W), ContDiffOn ℝ n F (U ×ˢ I) →
    ContDiffOn ℝ n (fun x ↦ ∫ t in (0 : ℝ)..1, F (x,t)) U := by
  intro n
  induction n with
  | zero =>
    intro W _ _ F hF
    exact contDiffOn_zero.mpr (continuous_parameter_integral F hF.continuousOn)
  | succ n ih =>
    intro W _ _ F hF
    letI : NormedAddCommGroup (E →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
    have hF' : ContDiffOn ℝ ((n : WithTop ℕ∞)+1) F (U ×ˢ I) := by
      simpa only [Nat.cast_succ] using hF
    have hn : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞)+1 := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hF₁ := hF'.of_le hn
    have hUQ : UniqueDiffOn ℝ (U ×ˢ I) := hU.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
    have hD : ContDiffOn ℝ n (spatialDerivative F U) (U ×ˢ I) :=
      (hF'.fderivWithin hUQ le_rfl).clm_comp contDiffOn_const
    let g (x : E) := ∫ t in (0 : ℝ)..1, F (x,t)
    let G (x : E) := ∫ t in (0 : ℝ)..1, spatialDerivative F U (x,t)
    have hDer (x : E) (hx : x ∈ U) : HasFDerivAt g (G x) x :=
      hasFDerivAt_parameter_integral hU F hF₁ x hx
    have hReg : ContDiffOn ℝ n G U := ih (spatialDerivative F U) hD
    have hReg' : ContDiffOn ℝ n (fderiv ℝ g) U :=
      hReg.congr (fun x hx ↦ (hDer x hx).fderiv)
    have hDiff : DifferentiableOn ℝ g U :=
      fun x hx ↦ (hDer x hx).differentiableAt.differentiableWithinAt
    have hS : ContDiffOn ℝ ((n : WithTop ℕ∞)+1) g U :=
      (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hDiff,by simp,hReg'⟩
    simpa only [Nat.cast_succ] using hS

/-- The true parameter integral of a smooth relative integrand is smooth.
This is not inferred merely from the existence of first derivatives. -/
theorem contDiffOn_parameter_integral {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set E} (hU : IsOpen U) (F : E × ℝ → W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ I)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, F (x,t)) U :=
  contDiffOn_infty.mpr fun n ↦
    contDiffOn_nat_parameter_integral hU n F (contDiffOn_infty.mp hF n)

end NativeDHSmoothParameterHigher

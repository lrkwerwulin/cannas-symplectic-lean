import CannasHarness.CodexAIGCChapter27CompactParameterIntegral

/-! Smoothness of integration over a fixed compact interval of jointly
smooth Banach-valued families over a proper parameter space. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup
open Set MeasureTheory
open scoped ContDiff Interval Topology

namespace CannasHarness.Smooth.Ch27SmoothParameterIntegral
open Ch27CompactParameterIntegral
universe u
variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def parameterDeriv (F : H × ℝ → E) (p : H × ℝ) : H →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ H ℝ)

theorem parameterDeriv_contDiffOn (F : H × ℝ → E)
    (V : Set (H × ℝ)) (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) :
    ContDiffOn ℝ ∞ (parameterDeriv F) V := by
  let P : ((H × ℝ) →L[ℝ] E) →L[ℝ] H →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hV).mp hF).2
  exact P.contDiff.comp_contDiffOn hD

theorem hasFDerivAt_parameterSlice (F : H × ℝ → E)
    (V : Set (H × ℝ)) (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (x : H) (t : ℝ) (hx : (x,t) ∈ V) :
    HasFDerivAt (fun y ↦ F (y,t)) (parameterDeriv F (x,t)) x := by
  let i := ContinuousLinearMap.inl ℝ H ℝ
  have hi : HasFDerivAt (fun y : H ↦ (y,t)) i x := by
    have hd := i.hasFDerivAt (x := x)
    have he := hd.add_const ((0 : H), t)
    exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y ↦ by simp [i]))
  have hdF := (hF.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  exact hdF.hasFDerivAt.comp x hi

variable [ProperSpace H]

private theorem parameterIntegral_finite (U : Set H) (hU : IsOpen U)
    (V : Set (H × ℝ)) (hV : IsOpen V) (a b : ℝ)
    (hUV : U ×ˢ uIcc a b ⊆ V) :
    ∀ (n : ℕ) {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [CompleteSpace Y] (F : H × ℝ → Y),
      ContDiffOn ℝ ∞ F V →
      ContDiffOn ℝ n (fun x ↦ ∫ t in a..b, F (x,t)) U := by
  intro n
  induction n with
  | zero =>
      intro Y _ _ _ F hF
      rw [Nat.cast_zero, contDiffOn_zero]
      have hD := parameterDeriv_contDiffOn F V hV hF
      intro x hx
      exact (hasFDerivAt_intervalIntegral_of_joint F (parameterDeriv F) U hU x hx a b
        (hF.continuousOn.mono hUV) (hD.continuousOn.mono hUV)
        (fun y hy t ht ↦ hasFDerivAt_parameterSlice F V hV hF y t (hUV ⟨hy,ht⟩))).continuousAt.continuousWithinAt
  | succ n ih =>
      intro Y _ _ _ F hF
      have hD := parameterDeriv_contDiffOn F V hV hF
      have hd (x : H) (hx : x ∈ U) :
          HasFDerivAt (fun y ↦ ∫ t in a..b, F (y,t)) (∫ t in a..b, parameterDeriv F (x,t)) x :=
        hasFDerivAt_intervalIntegral_of_joint F (parameterDeriv F) U hU x hx a b
          (hF.continuousOn.mono hUV) (hD.continuousOn.mono hUV)
          (fun y hy t ht ↦ hasFDerivAt_parameterSlice F V hV hF y t (hUV ⟨hy,ht⟩))
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ih (parameterDeriv F) hD).congr (fun x hx ↦ (hd x hx).fderiv)

theorem parameterIntegral_contDiffOn [CompleteSpace E] (F : H × ℝ → E)
    (U : Set H) (hU : IsOpen U) (V : Set (H × ℝ)) (hV : IsOpen V) (a b : ℝ)
    (hUV : U ×ˢ uIcc a b ⊆ V) (hF : ContDiffOn ℝ ∞ F V) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, F (x,t)) U :=
  contDiffOn_infty.mpr fun n ↦ parameterIntegral_finite U hU V hV a b hUV n F hF

end CannasHarness.Smooth.Ch27SmoothParameterIntegral

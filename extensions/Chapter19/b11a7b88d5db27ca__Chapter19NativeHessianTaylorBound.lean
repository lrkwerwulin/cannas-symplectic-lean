import CannasHarness.Chapter19ActualQuadraticTaylor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19NativeHessianTaylorBound
open Ch19ActualQuadraticTaylor
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A TRUE native Hessian lower bound along a TRUE straight segment yields
an ACTUAL nonlinear Taylor lower bound. Both parameter derivatives are
computed here, including one-sided endpoints; no Taylor/second-variation
identity or remainder estimate is an input. -/
theorem actual_hessian_taylor_lower_bound (U : Set V) (F : V → ℝ) (z w : V) (q : ℝ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hsegment : MapsTo (fun r : ℝ => z + r • w) (Icc (0 : ℝ) 1) U)
    (hH : ∀ r ∈ Icc (0 : ℝ) 1, 2 * q ≤ (fderiv ℝ (fderiv ℝ F) (z + r • w) w) w) :
    F z + fderiv ℝ F z w + q ≤ F (z + w) := by
  let line := fun r : ℝ => z + r • w
  let φ := fun r : ℝ => F (line r)
  let D := fun r : ℝ => fderiv ℝ F (line r) w
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hl (r : ℝ) : HasDerivAt line w r := by
    simpa only [line, zero_add, one_smul] using! (hasDerivAt_const (𝕜 := ℝ) (c := z) (x := r)).add ((hasDerivAt_id r).smul_const w)
  have hline : ContDiff ℝ ∞ line := by dsimp [line]; fun_prop
  have hφ : ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1) := hF.comp hline.contDiffOn hsegment
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : derivWithin φ (Icc (0 : ℝ) 1) r = D r := by
    have hp := hsegment hr
    have hfd := ((hF.differentiableOn (by simp)) _ hp).differentiableAt (hU.mem_nhds hp)
    have he := hfd.hasFDerivAt.comp_hasDerivAt r (hl r)
    exact he.hasDerivWithinAt.derivWithin (hu r hr)
  have hd2 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r =
        (fderiv ℝ (fderiv ℝ F) (line r) w) w := by
    have hp := hsegment hr
    have hF2 : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
    have hfd := ((hF2.differentiableOn (by simp)) _ hp).differentiableAt (hU.mem_nhds hp)
    have he := (hfd.hasFDerivAt.comp_hasDerivAt r (hl r)).clm_apply
      (hasDerivAt_const (𝕜 := ℝ) (c := w) (x := r))
    have hD : HasDerivAt D ((fderiv ℝ (fderiv ℝ F) (line r) w) w) r := by
      simpa only [map_zero, add_zero, zero_add] using! he
    rw [derivWithin_congr hd (hd r hr)]
    exact hD.hasDerivWithinAt.derivWithin (hu r hr)
  have hb := actual_quadratic_lower_bound φ q hφ (fun r hr => by rw [hd2 r hr]; exact hH r hr)
  rw [hd 0 ⟨le_rfl, zero_le_one⟩] at hb
  simpa only [φ, line, D, zero_smul, one_smul, add_zero] using hb

#print axioms actual_hessian_taylor_lower_bound
end CannasHarness.Variation.Ch19NativeHessianTaylorBound

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of the actual integral over the real finite
interval [0,1], on an open smooth neighborhood of a genuine local
compact rectangle. All domination and measurability follow from
that compact rectangle, not from additionally assumed estimates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Smooth.Ch18RadialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fixedIntervalSpatialDerivative (F : E×ℝ→ℝ) (x : E) (t : ℝ) : E→L[ℝ]ℝ :=
  (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem fixedIntervalSpatialDerivative_hasFDerivAt
    (F : E×ℝ→ℝ) (x : E) (t : ℝ) (hF : DifferentiableAt ℝ F (x,t)) :
    HasFDerivAt (fun y : E => F (y,t)) (fixedIntervalSpatialDerivative F x t) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

theorem fixedIntervalSpatialDerivative_continuousOn
    (F : E×ℝ→ℝ) {W : Set (E×ℝ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) :
    ContinuousOn (fun q : E×ℝ => fixedIntervalSpatialDerivative F q.1 q.2) W := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hF).2.continuousOn
  exact h.clm_comp continuousOn_const

theorem actual_fixed_interval_integral_differentiable
    (F : E×ℝ→ℝ) {W : Set (E×ℝ)} (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W)
    (x : E) {S : Set E} (hS : IsCompact S) (hSn : S∈𝓝 x)
    (hRect : S×ˢIcc (0:ℝ) 1 ⊆ W) :
    IntervalIntegrable (fixedIntervalSpatialDerivative F x) volume 0 1 ∧
    HasFDerivAt (fun y : E => ∫ t in (0:ℝ)..1, F (y,t))
      (∫ t in (0:ℝ)..1, fixedIntervalSpatialDerivative F x t) x := by
  let D := fixedIntervalSpatialDerivative F
  let J := Icc (0:ℝ) 1
  have hx : x∈S := mem_of_mem_nhds hSn
  have hDjoint := fixedIntervalSpatialDerivative_continuousOn F hW hF
  have hFr (y : E) (hy : y∈S) : ContinuousOn (fun t : ℝ => F (y,t)) J :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => hRect ⟨hy,ht⟩)
  have hDr : ContinuousOn (D x) J :=
    hDjoint.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => hRect ⟨hx,ht⟩)
  have hIntF (y : E) (hy : y∈S) : IntervalIntegrable (fun t : ℝ => F (y,t)) volume 0 1 :=
    (hFr y hy).intervalIntegrable_of_Icc zero_le_one
  have hIntD : IntervalIntegrable (D x) volume 0 1 :=
    hDr.intervalIntegrable_of_Icc zero_le_one
  have hMeas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun t : ℝ => F (y,t)) (volume.restrict (uIoc (0:ℝ) 1)) := by
    filter_upwards [hSn] with y hy
    exact (hIntF y hy).aestronglyMeasurable_restrict_uIoc
  have hAE : ∀ᵐ t ∂volume.restrict (uIoc (0:ℝ) 1), t∈J := by
    rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have hNorm : ContinuousOn (fun q : E×ℝ => ‖D q.1 q.2‖) (S×ˢJ) :=
    (hDjoint.norm).mono hRect
  obtain ⟨C,hC⟩ := (hS.prod isCompact_Icc).bddAbove_image hNorm
  have hBound : ∀ᵐ t ∂volume.restrict (uIoc (0:ℝ) 1), ∀ y∈S, ‖D y t‖≤C :=
    hAE.mono (fun t ht y hy => hC ⟨(y,t),⟨hy,ht⟩,rfl⟩)
  have hDiff : ∀ᵐ t ∂volume.restrict (uIoc (0:ℝ) 1), ∀ y∈S,
      HasFDerivAt (fun z : E => F (z,t)) (D y t) y := hAE.mono (fun t ht y hy =>
    fixedIntervalSpatialDerivative_hasFDerivAt F y t
      ((hF.contDiffAt (hW.mem_nhds (hRect ⟨hy,ht⟩))).differentiableAt (by simp)))
  exact ⟨hIntD,hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (bound:=fun _ => C) hSn hMeas (hIntF x hx)
    hIntD.aestronglyMeasurable_restrict_uIoc hBound intervalIntegrable_const hDiff⟩

#print axioms fixedIntervalSpatialDerivative_hasFDerivAt
#print axioms fixedIntervalSpatialDerivative_continuousOn
#print axioms actual_fixed_interval_integral_differentiable
end CannasHarness.Smooth.Ch18RadialPrimitive

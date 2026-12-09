import CannasHarness.CannasSix.Ch19.PointwiseEulerLagrange
import Mathlib.Tactic.Ring

/-! # Moving-endpoint first variation, with the boundary signs retained

For an actual coordinate Lagrangian and genuine smooth minimizing path,
the same verified affine variation is permitted to move its endpoints.
The interior Euler–Lagrange residual vanishes and the full boundary
pairing remains. This is not the already verified fixed-endpoint case. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
open CannasHarness.CannasSix.Ch19

namespace CannasHarness.Smooth.Ch04MovingVariation

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem actualPartials_smooth {a b : ℝ} (hab : a < b)
    {U : Set A} (hU : IsOpen U) (F : A × A → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) {gamma : ℝ → A}
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b)) (hMap : MapsTo gamma (Icc a b) U) :
    ContDiffOn ℝ ∞ (fun t ↦ positionPartial F (phase a b gamma t)) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun t ↦ velocityPartial F (phase a b gamma t)) (Icc a b) := by
  let V := U ×ˢ (univ : Set A)
  have hV : IsOpen V := hU.prod isOpen_univ
  have hdf := ((contDiffOn_infty_iff_fderiv_of_isOpen hV).mp hF).2
  have hd (z : A × A) (hz : z ∈ V) : DifferentiableAt ℝ F z :=
    ((hF z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hX := (hdf.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inl ℝ A A))).congr
    (fun z hz ↦ positionPartial_eq (hd z hz))
  have hB := (hdf.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ A A))).congr
    (fun z hz ↦ velocityPartial_eq (hd z hz))
  have hVm : MapsTo (phase a b gamma) (Icc a b) V := fun _ ht ↦ ⟨hMap ht,mem_univ _⟩
  have hP := phase_contDiffOn hab hGamma
  exact ⟨hX.comp hP hVm,hB.comp hP hVm⟩

/-- Keep both true endpoint terms for a solution of the actual interior
Euler–Lagrange equation. The variation vector is not zero at the ends. -/
theorem action_hasDerivAt_boundary_of_eulerLagrange {a b : ℝ} (hab : a < b)
    {U : Set A} (hU : IsOpen U) (F : A × A → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) {gamma c : ℝ → A}
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (hMap : MapsTo gamma (Icc a b) U) (hEL : EulerLagrangeOn F gamma a b) :
    HasDerivAt (fun eps ↦ action F (vary gamma c eps) a b)
      (velocityPartial F (phase a b gamma b) (c b) -
        velocityPartial F (phase a b gamma a) (c a)) 0 := by
  let S := Icc a b
  let X (t : ℝ) := positionPartial F (phase a b gamma t)
  let B (t : ℝ) := velocityPartial F (phase a b gamma t)
  let J (t : ℝ) := X t (c t) + B t (derivWithin c S t)
  have hReal := uniqueDiffOn_Icc hab
  obtain ⟨hX,hB⟩ := actualPartials_smooth hab hU F hF hGamma hMap
  have hBd := hB.differentiableOn (by simp)
  have hcd := hc.differentiableOn (by simp)
  have hJ : ContinuousOn J S :=
    (hX.continuousOn.clm_apply hc.continuousOn).add
      (hB.continuousOn.clm_apply (hc.continuousOn_derivWithin hReal (by simp)))
  have hD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u ↦ B u (c u)) (J t) t := by
    have ht' : t ∈ S := ⟨ht.1.le,ht.2.le⟩
    have hC : HasDerivWithinAt (fun _ : ℝ ↦ c t) (0 : A) S t :=
      hasDerivWithinAt_const t S (c t)
    have hEval : derivWithin (fun z ↦ B z (c t)) S t = derivWithin B S t (c t) := by
      have hh := ((hBd t ht').hasDerivWithinAt.clm_apply hC).derivWithin (hReal t ht')
      simpa only [map_zero,add_zero] using hh
    have hEq : X t (c t) = derivWithin B S t (c t) := (hEL t ht (c t)).trans hEval
    have hW : HasDerivWithinAt (fun u ↦ B u (c u)) (J t) S t := by
      dsimp only [J]
      rw [hEq]
      exact (hBd t ht').hasDerivWithinAt.clm_apply (hcd t ht').hasDerivWithinAt
    exact hW.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hFTC : (∫ t in a..b, J t) = B b (c b) - B a (c a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hB.continuousOn.clm_apply hc.continuousOn) hD
      (hJ.intervalIntegrable_of_Icc hab.le)
  have hVar : HasDerivAt (fun eps ↦ action F (vary gamma c eps) a b)
      (∫ t in a..b, J t) 0 :=
    action_hasDerivAt_firstVariation_raw hab hU F hF hGamma hc hMap
  rw [hFTC] at hVar
  exact hVar

/-- Moving-endpoint first variation for an actual fixed-endpoint minimizer:
the minimizer hypothesis is used only to obtain the interior equation;
the resulting derivative permits any actual two-endpoint variation. -/
theorem minimizing_action_hasDerivAt_boundary {a b : ℝ} (hab : a < b)
    {U : Set A} (hU : IsOpen U) (F : A × A → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) {gamma c : ℝ → A}
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (hMap : MapsTo gamma (Icc a b) U)
    (hmin : ∀ eta : ℝ → A, ContDiffOn ℝ ∞ eta (Icc a b) → MapsTo eta (Icc a b) U →
      eta a = gamma a → eta b = gamma b → action F gamma a b ≤ action F eta a b) :
    HasDerivAt (fun eps ↦ action F (vary gamma c eps) a b)
      (velocityPartial F (phase a b gamma b) (c b) -
        velocityPartial F (phase a b gamma a) (c a)) 0 :=
  action_hasDerivAt_boundary_of_eulerLagrange hab hU F hF hGamma hc hMap
    (minimizing_eulerLagrangeOn hab hU F hF hGamma hMap hmin)

/-- For the negative-half action the initial momentum occurs positively
and the terminal momentum negatively, with the literal factor 1/2. -/
theorem minimizing_negativeHalfAction_hasDerivAt_boundary {a b : ℝ} (hab : a < b)
    {U : Set A} (hU : IsOpen U) (F : A × A → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) {gamma c : ℝ → A}
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (hMap : MapsTo gamma (Icc a b) U)
    (hmin : ∀ eta : ℝ → A, ContDiffOn ℝ ∞ eta (Icc a b) → MapsTo eta (Icc a b) U →
      eta a = gamma a → eta b = gamma b → action F gamma a b ≤ action F eta a b) :
    HasDerivAt (fun eps ↦ -action F (vary gamma c eps) a b / 2)
      ((velocityPartial F (phase a b gamma a) (c a) -
        velocityPartial F (phase a b gamma b) (c b)) / 2) 0 := by
  let u := velocityPartial F (phase a b gamma a) (c a)
  let v := velocityPartial F (phase a b gamma b) (c b)
  have hNeg : HasDerivAt (fun eps ↦ -action F (vary gamma c eps) a b) (-(v - u)) 0 :=
    (minimizing_action_hasDerivAt_boundary hab hU F hF hGamma hc hMap hmin).neg
  have hEq : -(v - u) = u - v := by ring
  rw [hEq] at hNeg
  exact hNeg.div_const 2

end CannasHarness.Smooth.Ch04MovingVariation

import CannasHarness.CodexAIGCChapter05BilliardArcChange

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set

namespace CannasHarness.Smooth.Ch05Billiard

/-- Regular smooth periodic parametrization of the actual frontier, before
arclength normalization. This is not assumed to have unit speed. No local
orientation chart is included in this structure. -/
structure RegularPeriodicBoundary (T : ℝ) (K : Set Plane) (ρ : ℝ → Plane) : Prop where
  periodPositive : 0 < T
  smooth : ContDiff ℝ ∞ ρ
  regular : ∀ t, deriv ρ t ≠ 0
  periodic : Function.Periodic ρ T
  boundary : ∀ t, ρ t ∈ frontier K
  coversBoundary : ∀ p ∈ frontier K, ∃ t, ρ t = p
  injectiveModulo : ∀ t u, ρ t = ρ u → (t : AddCircle T) = (u : AddCircle T)

section
variable {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane} (H : RegularPeriodicBoundary T K ρ)

local notation "τ" => arclengthOrderIso ρ T H.periodPositive H.smooth H.regular H.periodic
local notation "L" => arclengthClock ρ T

/-- The same geometric boundary read in the genuine length coordinate. -/
def arcBoundaryCurve : ℝ → Plane := ρ ∘ (τ).symm

theorem arcBoundaryCurve_clock (t : ℝ) : arcBoundaryCurve H (arclengthClock ρ t) = ρ t := by
  change ρ ((τ).symm ((τ) t)) = ρ t
  rw [(τ).symm_apply_apply]

theorem arcBoundaryCurve_zero : arcBoundaryCurve H 0 = ρ 0 := by
  simpa only [arclengthClock_zero] using arcBoundaryCurve_clock H 0

theorem arcBoundaryCurve_smooth : ContDiff ℝ ∞ (arcBoundaryCurve H) :=
  H.smooth.comp (arclengthOrderIso_symm_smooth ρ T H.periodPositive H.smooth H.regular H.periodic)

theorem arcBoundaryCurve_hasDerivAt (s : ℝ) :
    HasDerivAt (arcBoundaryCurve H)
      (‖deriv ρ ((τ).symm s)‖⁻¹ • deriv ρ ((τ).symm s)) s := by
  have hτ := arclengthOrderIso_symm_hasDerivAt
    ρ T H.periodPositive H.smooth H.regular H.periodic s
  have hρ : HasDerivAt ρ (deriv ρ ((τ).symm s)) ((τ).symm s) :=
    (H.smooth.differentiable (by simp) _).hasDerivAt
  exact hρ.scomp s hτ

theorem arcBoundaryCurve_deriv_eq (s : ℝ) :
    deriv (arcBoundaryCurve H) s = ‖deriv ρ ((τ).symm s)‖⁻¹ • deriv ρ ((τ).symm s) :=
  (arcBoundaryCurve_hasDerivAt H s).deriv

theorem arcBoundaryCurve_unitSpeed (s : ℝ) : ‖deriv (arcBoundaryCurve H) s‖ = 1 := by
  rw [arcBoundaryCurve_deriv_eq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (H.regular _))

theorem arcBoundaryCurve_periodic : Function.Periodic (arcBoundaryCurve H) L := by
  intro s
  have he : (τ).symm (s+L) = (τ).symm s+T := by
    simpa only [one_zsmul] using arclengthDiffeomorph_symm_add_zsmul
      ρ T H.periodPositive H.smooth H.regular H.periodic s 1
  change ρ ((τ).symm (s+L)) = ρ ((τ).symm s)
  rw [he]
  exact H.periodic _

theorem arcBoundaryCurve_range : range (arcBoundaryCurve H) = frontier K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    exact H.boundary _
  · intro p hp
    obtain ⟨t,ht⟩ := H.coversBoundary p hp
    exact ⟨arclengthClock ρ t,(arcBoundaryCurve_clock H t).trans ht⟩

theorem arcBoundaryCurve_injectiveModulo (s t : ℝ) (h : arcBoundaryCurve H s = arcBoundaryCurve H t) :
    (s : AddCircle L) = (t : AddCircle L) := by
  have he := H.injectiveModulo ((τ).symm s) ((τ).symm t) h
  have hi := (arclengthOrderIso_preserves_period_classes
    ρ T H.periodPositive H.smooth H.regular H.periodic ((τ).symm s) ((τ).symm t)).mp he
  simpa only [OrderIso.apply_symm_apply] using hi

end

theorem outwardDetNormal_smul_tangent (a : Plane) (r : ℝ) :
    outwardDetNormal (r • a) = r • outwardDetNormal a := by
  apply ContinuousLinearMap.ext
  intro w
  rw [outwardDetNormal_apply,smul_apply,outwardDetNormal_apply]
  simp only [chordDet,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Existing outward defining charts are stable under a strictly positive
rescaling of the chosen tangent. This does not construct such charts. -/
theorem HasOutwardBoundaryChart.of_tangent_pos_smul {K : Set Plane} {p a : Plane}
    (h : HasOutwardBoundaryChart K p a) (r : ℝ) (hr : 0 < r) :
    HasOutwardBoundaryChart K p (r • a) := by
  obtain ⟨U,φ,c,hU,hp,hφ,hz,hc,hd,hs⟩ := h
  refine ⟨U,φ,c/r,hU,hp,hφ,hz,div_pos hc hr,?_,hs⟩
  rw [outwardDetNormal_smul_tangent,smul_smul,div_mul_cancel₀ _ hr.ne']
  exact hd

/-- The explicit input expected by the completed global billiard theorem:
arclength reparametrization supplies period, unit speed, coverage and
quotient injectivity. Positive-orientation defining charts are carried
along if they were supplied for the original regular parametrization. -/
theorem regularBoundary_to_periodicUnitBoundary {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane}
    (H : RegularPeriodicBoundary T K ρ)
    (hchart : ∀ t, HasOutwardBoundaryChart K (ρ t) (deriv ρ t)) :
    PeriodicUnitBoundary (arclengthClock ρ T) K (arcBoundaryCurve H) where
  periodPositive := arclengthClock_length_pos ρ T H.periodPositive H.smooth H.regular
  oriented := {
    smooth := arcBoundaryCurve_smooth H
    unitTangent := arcBoundaryCurve_unitSpeed H
    boundary := fun s ↦ arcBoundaryCurve_range H ▸ mem_range_self s
    coversBoundary := by
      intro p hp
      obtain ⟨t,ht⟩ := H.coversBoundary p hp
      exact ⟨arclengthClock ρ t,(arcBoundaryCurve_clock H t).trans ht⟩
    outwardChart := by
      intro s
      let t := (arclengthOrderIso ρ T H.periodPositive H.smooth H.regular H.periodic).symm s
      change HasOutwardBoundaryChart K (ρ t) (deriv (arcBoundaryCurve H) s)
      rw [arcBoundaryCurve_deriv_eq]
      exact (hchart t).of_tangent_pos_smul _ (inv_pos.mpr (norm_pos_iff.mpr (H.regular t))) }
  periodic := arcBoundaryCurve_periodic H
  injectiveModulo := arcBoundaryCurve_injectiveModulo H

end CannasHarness.Smooth.Ch05Billiard

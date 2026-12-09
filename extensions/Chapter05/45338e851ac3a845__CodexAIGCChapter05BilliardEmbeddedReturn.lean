import CannasHarness.CodexAIGCChapter05BilliardEmbeddedGraph
import CannasHarness.CodexAIGCChapter05BilliardOutwardLift
import CannasHarness.CodexAIGCChapter05BilliardAnnulusArea

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Manifold Topology
open Set

namespace CannasHarness.Smooth.Ch05Billiard

theorem UniqueTangentContact.smul_tangent {K : Set Plane} {p a : Plane}
    (H : UniqueTangentContact K p a) (r : ℝ) (hr : r ≠ 0) :
    UniqueTangentContact K p (r • a) := by
  intro t ht
  have he : flightRay p (r • a) t = flightRay p a (t*r) := by
    simp only [flightRay,smul_smul]
  exact (mul_eq_zero.mp (H _ (he ▸ ht))).resolve_right hr

/-- Arclength normalization still gives a regular embedded periodic
marking of the same actual frontier. -/
theorem arclength_regularPeriodicBoundary {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane}
    (H : RegularPeriodicBoundary T K ρ) :
    RegularPeriodicBoundary (arclengthClock ρ T) K (arcBoundaryCurve H) where
  periodPositive := arclengthClock_length_pos ρ T H.periodPositive H.smooth H.regular
  smooth := arcBoundaryCurve_smooth H
  regular := by
    intro t ht
    have h := arcBoundaryCurve_unitSpeed H t
    simp [ht] at h
  periodic := arcBoundaryCurve_periodic H
  boundary := fun t ↦ arcBoundaryCurve_range H ▸ mem_range_self t
  coversBoundary := by
    intro p hp
    obtain ⟨t,ht⟩ := H.coversBoundary p hp
    exact ⟨arclengthClock ρ t,(arcBoundaryCurve_clock H t).trans ht⟩
  injectiveModulo := arcBoundaryCurve_injectiveModulo H

theorem arcBoundaryCurve_deriv_at_clock {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane}
    (H : RegularPeriodicBoundary T K ρ) (t : ℝ) :
    deriv (arcBoundaryCurve H) (arclengthClock ρ t) = ‖deriv ρ t‖⁻¹ • deriv ρ t := by
  let e := arclengthOrderIso ρ T H.periodPositive H.smooth H.regular H.periodic
  have he : e.symm (arclengthClock ρ t) = t := e.symm_apply_apply t
  rw [arcBoundaryCurve_deriv_eq]
  change ‖deriv ρ (e.symm (arclengthClock ρ t))‖⁻¹ •
    deriv ρ (e.symm (arclengthClock ρ t)) = _
  rw [he]

/-- Under the explicitly stated geometric table/embedded marking and
orientation assumptions, no local-graph or local-side hypothesis is
required as extra input to the global billiard result. -/
theorem regularEmbeddedBoundary_periodicUnitBoundary
    {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane}
    (H : RegularPeriodicBoundary T K ρ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (hline : ∀ t, UniqueTangentContact K (ρ t) (deriv ρ t))
    (c : Plane) (hc : c ∈ interior K) (t₀ : ℝ)
    (hside : outwardDetNormal (deriv ρ t₀) (c-ρ t₀) < 0) :
    PeriodicUnitBoundary (arclengthClock ρ T) K (arcBoundaryCurve H) := by
  have hL (s : ℝ) : UniqueTangentContact K (arcBoundaryCurve H s) (deriv (arcBoundaryCurve H) s) := by
    let t := (arclengthOrderIso ρ T H.periodPositive H.smooth H.regular H.periodic).symm s
    change UniqueTangentContact K (ρ t) (deriv (arcBoundaryCurve H) s)
    rw [arcBoundaryCurve_deriv_eq]
    exact (hline t).smul_tangent _ (inv_ne_zero (norm_ne_zero_iff.mpr (H.regular t)))
  have hS :
      outwardDetNormal (deriv (arcBoundaryCurve H) (arclengthClock ρ t₀))
        (c-arcBoundaryCurve H (arclengthClock ρ t₀)) < 0 := by
    rw [arcBoundaryCurve_deriv_at_clock H t₀,arcBoundaryCurve_clock H t₀,
      outwardDetNormal_smul_tangent,smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (H.regular t₀))) hside
  apply arcBoundary_periodicUnitBoundary_of_localGraphs H hK hcv hL c hc (arclengthClock ρ t₀) hS
  intro s
  obtain ⟨g,r,hr,hg,hg₀,hgD,hG⟩ :=
    embeddedBoundary_exists_localFrontierGraph (arclength_regularPeriodicBoundary H) s
      (arcBoundaryCurve_unitSpeed H s)
  exact ⟨g,r,hr,fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt,hg₀,hgD,hG⟩

section
variable {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane} [Fact (0 < arclengthClock ρ T)]
  (H : RegularPeriodicBoundary T K ρ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
  (hline : ∀ t, UniqueTangentContact K (ρ t) (deriv ρ t))
  (c : Plane) (hc : c ∈ interior K) (t₀ : ℝ)
  (hside : outwardDetNormal (deriv ρ t₀) (c-ρ t₀) < 0)

local notation "L" => arclengthClock ρ T
local notation "Iφ" => 𝓘(ℝ,Phase)

/-- The previously verified physical return now takes only the stated
global table, regular embedded period marking, unique tangent-line
contact and one oriented interior sign as geometric input. -/
def regularEmbeddedBoundary_returnDiffeomorph :
    BilliardAnnulus L ≃ₘ⟮Iφ,Iφ⟯ BilliardAnnulus L :=
  annulusReturnDiffeomorph
    (regularEmbeddedBoundary_periodicUnitBoundary H hK hcv hline c hc t₀ hside) hK hcv

theorem regularEmbeddedBoundary_return_pullback_area :
    Form.pullback (regularEmbeddedBoundary_returnDiffeomorph H hK hcv hline c hc t₀ hside)
      (annulusAreaForm L) = annulusAreaForm L :=
  annulusReturnDiffeomorph_pullback_area
    (regularEmbeddedBoundary_periodicUnitBoundary H hK hcv hline c hc t₀ hside) hK hcv

end

end CannasHarness.Smooth.Ch05Billiard

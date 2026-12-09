import CannasHarness.CodexAIGCChapter05BilliardOutwardSupport
import CannasHarness.CodexAIGCChapter05BilliardArcBoundary

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set

namespace CannasHarness.Smooth.Ch05Billiard

/-- The correct normal sign does not have to be provided at each mark.
For one fixed interior point, the normal component cannot vanish at any
mark, and continuity propagates the sign from a single reference mark. -/
theorem outwardSign_from_one_mark
    (K : Set Plane) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) (hu : ∀ t, ‖deriv χ t‖ = 1)
    (hb : ∀ t, χ t ∈ frontier K)
    (hline : ∀ t, UniqueTangentContact K (χ t) (deriv χ t))
    (c : Plane) (hc : c ∈ interior K) (t₀ : ℝ)
    (hs₀ : outwardDetNormal (deriv χ t₀) (c-χ t₀) < 0) :
    ∀ t, outwardDetNormal (deriv χ t) (c-χ t) < 0 := by
  let f := fun t : ℝ ↦ outwardDetNormal (deriv χ t) (c-χ t)
  have hf : Continuous f := by
    have hcχ : Continuous (fun t ↦ c-χ t) := continuous_const.sub hχ.continuous
    have hd := (contDiff_infty_iff_deriv.mp hχ).2.continuous
    have hproj (i : Fin 2) : Continuous (fun a : Plane ↦ a i) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
    change Continuous (fun t ↦ outwardDetNormal (deriv χ t) (c-χ t))
    simp only [outwardDetNormal_apply,chordDet]
    exact (((hproj 0).comp hcχ).mul ((hproj 1).comp hd)).sub
      (((hproj 1).comp hcχ).mul ((hproj 0).comp hd))
  have hNZ : ∀ t ∈ (univ : Set ℝ), f t ≠ 0 := by
    intro t _ hzero
    have he := uniqueTangentContact_noOtherTablePoint K hK hcv _ _ (hu t)
      (hb t) (hline t) c (interior_subset hc) hzero
    exact (Set.disjoint_left.mp disjoint_interior_frontier hc) (he.symm ▸ hb t)
  intro t
  exact isPreconnected_univ.gt_of_ne hf.continuousOn hNZ
    ⟨t₀,mem_univ _,hs₀⟩ (mem_univ t)

/-- The actual normalized lift now supplies all the previously assumed
outward defining charts, given local zero-set graph data and the geometric
tangent-line condition. The construction of those local graphs themselves
is deliberately not asserted here. -/
theorem arcBoundary_periodicUnitBoundary_of_localGraphs
    {T : ℝ} {K : Set Plane} {ρ : ℝ → Plane}
    (H : RegularPeriodicBoundary T K ρ) (hK : IsCompact K) (hcv : StrictConvex ℝ K)
    (hline : ∀ t, UniqueTangentContact K (arcBoundaryCurve H t) (deriv (arcBoundaryCurve H) t))
    (c : Plane) (hc : c ∈ interior K) (t₀ : ℝ)
    (hside : outwardDetNormal (deriv (arcBoundaryCurve H) t₀) (c-arcBoundaryCurve H t₀) < 0)
    (hgraphs : ∀ t, ∃ (g : ℝ → ℝ) (r : ℝ), 0 < r ∧ ContinuousOn g (Icc (-r) r) ∧
      g 0 = 0 ∧ HasDerivAt g 0 0 ∧
      FrontierIsGraphAt K (arcBoundaryCurve H t) (deriv (arcBoundaryCurve H) t) g) :
    PeriodicUnitBoundary (arclengthClock ρ T) K (arcBoundaryCurve H) := by
  have hb : ∀ t, arcBoundaryCurve H t ∈ frontier K := fun t ↦
    arcBoundaryCurve_range H ▸ mem_range_self t
  have hneg := outwardSign_from_one_mark K hK hcv _ (arcBoundaryCurve_smooth H)
    (arcBoundaryCurve_unitSpeed H) hb hline c hc t₀ hside
  refine ⟨arclengthClock_length_pos ρ T H.periodPositive H.smooth H.regular,
    ⟨arcBoundaryCurve_smooth H,arcBoundaryCurve_unitSpeed H,hb,?_,?_⟩,
    arcBoundaryCurve_periodic H,arcBoundaryCurve_injectiveModulo H⟩
  · intro p hp
    obtain ⟨t,ht⟩ := H.coversBoundary p hp
    exact ⟨arclengthClock ρ t,(arcBoundaryCurve_clock H t).trans ht⟩
  · intro t
    obtain ⟨g,r,hr,hg,hg₀,hgD,hG⟩ := hgraphs t
    exact outwardBoundaryChart_of_localGraph_uniqueTangent K hK hcv _ _
      (arcBoundaryCurve_unitSpeed H t) (hb t) (hline t) c hc (hneg t) g r hr hg hg₀ hgD hG

end CannasHarness.Smooth.Ch05Billiard

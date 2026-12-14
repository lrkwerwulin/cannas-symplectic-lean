import CannasHarness.Chapter28ActualConvexHullFromFiniteExtremeValues
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualConvexHullFromFiniteExtremeValues
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two true candidate sets use the same open-segment test
transported by the actual linear coordinates and their inverse. -/
theorem originalRangeExtremePoints_image_cle (e : E ≃L[ℝ] F) (P : Set E) :
    originalRangeExtremePoints (e '' P) = e '' originalRangeExtremePoints P := by
  ext w
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := hw.1
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    intro x hx y hy hp
    obtain ⟨a,b,ha,hb,hab,he⟩ := hp
    have hI : e z ∈ openSegment ℝ (e x) (e y) := by
      refine ⟨a,b,ha,hb,hab,?_⟩
      simpa only [map_add,map_smul] using congrArg e he
    exact e.injective (hw.2 (mem_image_of_mem e hx) (mem_image_of_mem e hy) hI)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨mem_image_of_mem e hz.1,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hp
    obtain ⟨a,b,ha,hb,hab,he⟩ := hp
    have hI : z ∈ openSegment ℝ x y := by
      refine ⟨a,b,ha,hb,hab,e.injective ?_⟩
      simpa only [map_add,map_smul] using he
    exact congrArg e (hz.2 hx hy hI)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- No inner product is imposed on the original normed target. The
finite coordinate equivalence preserves the literal extreme set and
the actual convex hull in both directions. -/
theorem actualFiniteDimensionalCompactConvex_eq_hull_of_finite_extremeValues
    [FiniteDimensional ℝ E] (P : Set E) (hComp : IsCompact P) (hConv : Convex ℝ P)
    (hV : (originalRangeExtremePoints P).Finite) :
    P = convexHull ℝ (originalRangeExtremePoints P) := by
  let e₁ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let e := e₁.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  have hP' : IsCompact (e '' P) := hComp.image e.continuous
  have hConv' : Convex ℝ (e '' P) := hConv.linear_image e.toLinearEquiv.toLinearMap
  have hV' : (originalRangeExtremePoints (e '' P)).Finite := by
    rw [originalRangeExtremePoints_image_cle]
    exact hV.image e
  have he : e '' P = e '' convexHull ℝ (originalRangeExtremePoints P) := by
    calc
      e '' P = convexHull ℝ (originalRangeExtremePoints (e '' P)) :=
        actualCompactConvex_eq_hull_of_finite_extremeValues _ hP' hConv' hV'
      _ = convexHull ℝ (e '' originalRangeExtremePoints P) := by
        rw [originalRangeExtremePoints_image_cle]
      _ = e '' convexHull ℝ (originalRangeExtremePoints P) :=
        (e.toLinearEquiv.toLinearMap.image_convexHull _).symm
  exact e.injective.image_injective he

section Original
variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]

/-- The same original moment image equals the hull of its exact
attained extreme values, from compactness, genuine convexity and
actual centered orbit charts. No H-input, lattice marking or
fibre-connectedness assumption is invoked. -/
theorem actualOriginalMoment_eq_finite_exact_vertex_hull [FiniteDimensional ℝ E]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hConv : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x) :
    (originalRangeExtremePoints (range μ)).Finite ∧
      range μ = convexHull ℝ (originalRangeExtremePoints (range μ)) := by
  have hF := originalActualMoment_extremeValues_finite μ hInv hμ w
  exact ⟨hF,actualFiniteDimensionalCompactConvex_eq_hull_of_finite_extremeValues
    (range μ) (isCompact_range hμ) hConv hF⟩
end Original

#print axioms originalRangeExtremePoints_image_cle
#print axioms actualFiniteDimensionalCompactConvex_eq_hull_of_finite_extremeValues
#print axioms actualOriginalMoment_eq_finite_exact_vertex_hull
end CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull

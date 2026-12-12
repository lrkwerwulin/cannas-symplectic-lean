import CannasHarness.Chapter27NativeCriticalFixedCircle
import CannasHarness.Chapter27ActualRestrictedMomentMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27GeneralConvexity

section Generator
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- In one real Lie-algebra dimension, evaluation on any genuine nonzero
generator determines the ACTUAL native dual covector. -/
theorem generator_evaluation_injective (hdim : Module.finrank ℝ D = 1)
    (X : D) (hX : X ≠ 0) : Function.Injective (fun ell : D →L[ℝ] ℝ => ell X) := by
  intro a b hab
  apply ContinuousLinearMap.ext
  intro Y
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hdim Y
  exact (congrArg a hr).symm.trans ((a.map_smul r X).trans
    ((congrArg (fun z : ℝ => r • z) hab).trans
      ((b.map_smul r X).symm.trans (congrArg b hr))))
end Generator

section ConvexImage
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [PreconnectedSpace M]

/-- The book's genuine B_1 conclusion in the ACTUAL dual Lie algebra,
for arbitrary-dimensional M, not merely for a toric surface. -/
theorem one_dimensional_image_convex (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    Convex ℝ (range μ) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨q,rfl⟩ := hv
  have hs := moment_component_image_convex ψ w μ hμ X
  obtain ⟨r,hr⟩ := hs (mem_range_self p) (mem_range_self q) ha hb hab
  refine ⟨r,generator_evaluation_injective hdim X hX ?_⟩
  change μ r X = a • μ p X + b • μ q X
  exact hr

#print axioms one_dimensional_image_convex
end ConvexImage

section CircleHull
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Both scalar extrema are attained at GENUINE whole-group fixed points.
Compact M is arbitrary-dimensional; no fixed points are supplied. -/
theorem one_dimensional_fixed_extrema [CompactSpace M] [Nonempty M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    ∃ pLo pHi : M, (∀ g : G, ψ.action g pLo = pLo) ∧
      (∀ g : G, ψ.action g pHi = pHi) ∧
      ∀ q : M, μ pLo X ≤ μ q X ∧ μ q X ≤ μ pHi X := by
  obtain ⟨pLo,hmin,hzeroLo⟩ := moment_component_attains_max_zero ψ w μ hμ (-X)
  obtain ⟨pHi,hmax,hzeroHi⟩ := moment_component_attains_max_zero ψ w μ hμ X
  have hfLo : ∀ g : G, ψ.action g pLo = pLo :=
    (one_dimensional_critical_iff_fixed ψ w μ hμ hdim (-X) (neg_ne_zero.mpr hX) pLo).mp
      ((moment_component_critical_iff ψ w μ hμ (-X) pLo).mpr hzeroLo)
  have hfHi : ∀ g : G, ψ.action g pHi = pHi :=
    (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX pHi).mp
      ((moment_component_critical_iff ψ w μ hμ X pHi).mpr hzeroHi)
  refine ⟨pLo,pHi,hfLo,hfHi,?_⟩
  intro q
  refine ⟨?_,hmax q⟩
  simpa only [map_neg,neg_le_neg_iff] using hmin q

/-- Genuine one-dimensional convex-hull conclusion of27.1, on arbitrary-
dimensional compact connected M, with actual constructed fixed extrema.
This does NOT prove A_1 / connectedness of moment fibers. -/
theorem one_dimensional_image_eq_fixed_convexHull [CompactSpace M] [ConnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) := by
  obtain ⟨pLo,pHi,hfLo,hfHi,hbounds⟩ := one_dimensional_fixed_extrema ψ w μ hμ hdim X hX
  have hc := one_dimensional_image_convex ψ w μ hμ hdim X hX
  have hleft : μ pLo ∈ convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
    subset_convexHull ℝ _ ⟨pLo,hfLo,rfl⟩
  have hright : μ pHi ∈ convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) :=
    subset_convexHull ℝ _ ⟨pHi,hfHi,rfl⟩
  apply Subset.antisymm
  · rintro u ⟨p,rfl⟩
    have hs : μ p X ∈ segment ℝ (μ pLo X) (μ pHi X) := by
      rw [segment_eq_Icc (hbounds pHi).1]
      exact hbounds p
    obtain ⟨a,b,ha,hb,hab,hsum⟩ := hs
    have hv : a • μ pLo + b • μ pHi = μ p := by
      apply generator_evaluation_injective hdim X hX
      change a • μ pLo X + b • μ pHi X = μ p X
      exact hsum
    have h := (convex_convexHull ℝ _).segment_subset hleft hright
      ⟨a,b,ha,hb,hab,hv⟩
    exact h
  · apply convexHull_min ?_ hc
    rintro u ⟨p,_hp,rfl⟩
    exact mem_range_self p

/-- The literal B_1 and fixed-hull claims, with a nonzero generator
DERIVED from dimension1 rather than supplied as theorem input. No
connected-level conclusion or full27.1 acceptance is asserted. -/
theorem one_dimensional_convexity_and_fixed_hull [CompactSpace M] [ConnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) :
    Convex ℝ (range μ) ∧
      range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p = p}) := by
  obtain ⟨X,hX,_hspan⟩ := (finrank_eq_one_iff').mp hdim
  exact ⟨one_dimensional_image_convex ψ w μ hμ hdim X hX,
    one_dimensional_image_eq_fixed_convexHull ψ w μ hμ hdim X hX⟩

#print axioms generator_evaluation_injective
#print axioms one_dimensional_fixed_extrema
#print axioms one_dimensional_image_eq_fixed_convexHull
#print axioms one_dimensional_convexity_and_fixed_hull
end CircleHull
end CannasHarness.Smooth.Ch27GeneralConvexity

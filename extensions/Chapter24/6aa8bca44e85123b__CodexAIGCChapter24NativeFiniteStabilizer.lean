import CannasHarness.CodexAIGCChapter24NativeLocallyInjective
import Mathlib.Geometry.Manifold.Algebra.LieGroup

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Topology
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteStabilizer

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem orbitMap_contMDiff (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun g ↦ ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

/-- The identity is isolated in the actual stabilizer once the differential
of the actual orbit map is injective. A group translation then supplies the
discrete topology of the entire subgroup. -/
theorem stabilizer_discrete_of_orbit_injective [LieGroup 𝓘(ℝ,D) ∞ G]
    (ψ : SmoothAction D G E M) (p : M) (h : Function.Injective (orbitLinear ψ p)) :
    DiscreteTopology ↥(ψ.stabilizer p) := by
  let o := fun g : G ↦ ψ.action g p
  let S := ψ.stabilizer p
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,D) ∞
  have H : Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) o 1) := h
  obtain ⟨U,hU,h1,hInj⟩ := exists_open_injOn_of_injective_mfderiv
    ((orbitMap_contMDiff ψ p).contMDiffAt (x := (1 : G))) H
  have he : (Subtype.val : S → G) ⁻¹' U = ({1} : Set S) := by
    ext g
    constructor
    · intro hg
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      change g.val = 1
      have hh : o g.val = p := g.property
      exact hInj hg h1 (hh.trans (ψ.one p).symm)
    · intro hg
      have hh : g = 1 := mem_singleton_iff.mp hg
      subst g
      exact h1
  apply discreteTopology_of_isOpen_singleton_one
  rw [← he]
  exact hU.preimage continuous_subtype_val

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem stabilizer_closed [T1Space M]
    (ψ : SmoothAction D G E M) (p : M) : IsClosed ((ψ.stabilizer p : Subgroup G) : Set G) := by
  change IsClosed ((fun g : G ↦ ψ.action g p) ⁻¹' {p})
  exact isClosed_singleton.preimage (orbitMap_contMDiff ψ p).continuous

/-- The finite stabilizer implication of §24.5. The compact Lie group is
not assumed to act freely, and the conclusion concerns the actual
stabilizer subgroup (not the kernel type of an infinitesimal model). -/
theorem stabilizer_finite_of_moment_regular
    [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T1Space M]
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ)
    (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    Finite ↥(ψ.stabilizer p) := by
  letI : CompactSpace ↥(ψ.stabilizer p) :=
    isCompact_iff_compactSpace.mp (stabilizer_closed ψ p).isCompact
  letI : DiscreteTopology ↥(ψ.stabilizer p) :=
    stabilizer_discrete_of_orbit_injective ψ p
      ((moment_surjective_iff_orbit_injective ψ η μ hμ p).mp hreg)
  exact finite_of_compact_of_discrete

end CannasHarness.Smooth.Ch24FiniteStabilizer

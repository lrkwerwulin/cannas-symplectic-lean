import CannasHarness.Chapter22ActualHW17CoadjointOrbitLocalSection

/-! Independently use the original group orbits to test exact local fibers,
injective actual parametrization, and the genuine subgroup fiber at 1. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
open CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHW17NativeSectionRAW

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)

theorem rawOriginalOrbitLocalFiberIff (ξ : D) (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∃ c : D →L[ℝ] OrbitHorzAt I ξ g,
      ∀ h ∈ U, ∀ k ∈ U,
        actualCoadjoint I h ξ = actualCoadjoint I k ξ ↔ c (actualCoadjoint I h ξ) = c (actualCoadjoint I k ξ) := by
  obtain ⟨P⟩ := coadjointOrbit_actualLocalSection I ξ g
  refine ⟨P.U,P.openU,P.baseMem,P.horiz,?_⟩
  intro h hh k hk
  constructor
  · exact congrArg P.horiz
  · intro hP
    rw [← P.actualFactor h hh,← P.actualFactor k hk,hP]

theorem rawOriginalOrbitInjectiveLocalParametrization (ξ : D) (g : G) :
    ∃ V : Set (OrbitHorzAt I ξ g), IsOpen V ∧
      ∃ σ : OrbitHorzAt I ξ g → G, ContMDiffOn 𝓘(ℝ,OrbitHorzAt I ξ g) I ∞ σ V ∧
        ∃ r ∈ V, σ r = g ∧ InjOn (fun v => actualCoadjoint I (σ v) ξ) V := by
  obtain ⟨P⟩ := coadjointOrbit_actualLocalSection I ξ g
  refine ⟨P.V,P.openV,P.sectionFun,P.sectionSmooth,_,P.sourceHoriz g P.baseMem,P.baseExact,?_⟩
  intro r hr s hs he
  have h := congrArg P.horiz he
  rwa [P.sectionRight r hr,P.sectionRight s hs] at h

theorem rawOriginalStabilizerLocalHorizontalFiber (ξ : D) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∃ c : D →L[ℝ] OrbitHorzAt I ξ (1 : G),
      ∀ h ∈ U, h ∈ actualCoadjointStabilizer I ξ ↔ c (actualCoadjoint I h ξ) = c ξ := by
  obtain ⟨U,hU,h1,c,hFib⟩ := rawOriginalOrbitLocalFiberIff I ξ (1 : G)
  refine ⟨U,hU,h1,c,?_⟩
  intro h hh
  rw [actualCoadjointStabilizer_mem]
  have h := hFib h hh 1 h1
  rwa [actualCoadjoint_one] at h

#print axioms rawOriginalOrbitLocalFiberIff
#print axioms rawOriginalOrbitInjectiveLocalParametrization
#print axioms rawOriginalStabilizerLocalHorizontalFiber
end CannasHW17NativeSectionRAW

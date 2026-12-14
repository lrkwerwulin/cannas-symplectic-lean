import CannasHarness.Chapter24ActualFirstLevelOrbitChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelOrbitChartRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitPatchTransition
open Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Literal quotient carrier, open chart covers and actual coordinate
readouts, not a comparison of replacement quotient spaces. -/
theorem literalFirstRestrictedOrbitChartCoverage (hN : IsClosed (N : Set G)) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let π := Quotient.mk (MulAction.orbitRel N L)
    ∀ y : Quotient (MulAction.orbitRel N L), ∃ p : L,
      let G₁ : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
      let V := actualSliceComplement G₁
      letI := nativeActionSliceProductCharts C N V
      let c₀ := chartAt K p
      let dc : K →L[ℝ] K := mfderiv IK IK (c₀ : L → K) p
      ∃ (B : Opens V) (R : Opens L)
        (d : Diffeomorph 𝓘(ℝ,C × V) IK (nativeSaturatedProductDomain (H := N) B) R ∞)
        (e : OpenPartialHomeomorph (Quotient (MulAction.orbitRel N L)) V),
        y ∈ e.source ∧ e.source = π '' (R : Set L) ∧ e.target = (B : Set V) ∧
        (∀ x : R, e (π x.val) = (d.symm x).val.2) ∧
        ∀ v : B, e.symm v.val = π (c₀.symm (c₀ p + dc (v.val : K))) := by
  letI := A
  letI : MulAction N L := asMulAction (actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi)
  dsimp only
  intro y
  obtain ⟨p,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p))
  obtain ⟨B,R,d,e,_,hc,_,hInv⟩ := actual_firstLevel_orbitChart_at ψ w μ hm N hi hN p
  exact ⟨p,B,R,d,e.chart,hc,e.source_eq,e.target_eq,e.coordinate,hInv⟩

/-- On literal same-level representatives, the second inverse is
evaluated at the first original unit representative, with the exact overlap condition. -/
theorem literalFirstRestrictedOrbitOverlap (p₁ p₂ : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let V₁ := actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p₁)
    let V₂ := actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p₂)
    ∀ (B₁ : Opens V₁) (R₁ : Opens L) (B₂ : Opens V₂) (R₂ : Opens L)
      (d₁ : nativeSaturatedProductDomain (H := N) B₁ ≃ₜ R₁)
      (d₂ : nativeSaturatedProductDomain (H := N) B₂ ≃ₜ R₂)
      (c₁ : NativeOrbitPatchChart a B₁ R₁ d₁) (c₂ : NativeOrbitPatchChart a B₂ R₂ d₂),
      (∀ n : N, a.action n '' (R₂ : Set L) = R₂) →
      ∀ v : B₁,
        let z : L := (d₁ ⟨((1 : N),v.val),mem_univ _,v.property⟩).val
        (c₁.chart.symm v.val ∈ c₂.chart.source ↔ z ∈ (R₂ : Set L)) ∧
          (c₁.chart.symm v.val ∈ c₂.chart.source →
            ∃ hz : z ∈ (R₂ : Set L), c₂.chart (c₁.chart.symm v.val) = (d₂.symm ⟨z,hz⟩).val.2) := by
  letI := A
  dsimp only
  intro B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs v
  let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
  exact ⟨native_orbitPatch_transition_mem a B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs v,
    native_orbitPatch_transition_formula a B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs v⟩

#print axioms literalFirstRestrictedOrbitChartCoverage
#print axioms literalFirstRestrictedOrbitOverlap
end CannasHarness.Smooth.Ch24ActualFirstLevelOrbitChartRaw


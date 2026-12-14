import CannasHarness.Chapter24ActualFirstLevelLocalSlice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelLocalSliceRaw

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualFirstLevelLocalSlice Ch30ActualSliceLevelAtlas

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

/-- Check the literal true orbit and chart derivatives, their
sum and the smooth local inverse on the unchanged native first level. -/
theorem literalFirstLevelLocalSlice (p : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let S : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
    let V := actualSliceComplement S
    letI := nativeActionSliceProductCharts C N V
    let U := nativeActionSliceDomain (H := N) p (actualSliceComplement S).subtypeL
    let c := chartAt K p
    let dc : K →L[ℝ] K := mfderiv IK IK (c : L → K) p
    let Φ : N × V → L := fun z ↦ a.action z.1 (c.symm (c p + dc (z.2 : K)))
    let B : (C × V) →L[ℝ] K := mfderiv (ModelWithCorners.prod 𝓘(ℝ,C) 𝓘(ℝ,V)) IK Φ ((1 : N),0)
    (∀ (X : C) (v : V), B (X,v) = S X + (v : K)) ∧ Bijective B ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ,C × V) IK U L ∞,
        nativeActionSliceCenter a p ∈ e.source ∧ p ∈ e.target ∧
        (∀ z ∈ e.source, e z = Φ z.val ∧ e.symm (Φ z.val) = z) ∧
        ∀ y ∈ e.target, Φ (e.symm y).val = y := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p))
  have jet := actual_firstLevel_localSlice_action_jet ψ w μ hm N hi p
  have bi := actual_sliceSum_bijective (actualFirstLevelGeneratorMap ψ w μ hm N hi p)
    (actual_firstLevel_generator_injective ψ w μ hm N hi p)
  obtain ⟨e,he,ht,hf,hinv⟩ := actual_firstLevel_localSlice_inverse ψ w μ hm N hi p
  refine ⟨fun X v ↦ DFunLike.congr_fun jet (X,v),jet.symm ▸ bi,⟨e,he,ht,?_,hinv⟩⟩
  intro z hz
  exact ⟨hf z hz,(congrArg e.symm (hf z hz)).symm.trans (e.left_inv hz)⟩

#print axioms literalFirstLevelLocalSlice
end CannasHarness.Smooth.Ch24ActualFirstLevelLocalSliceRaw


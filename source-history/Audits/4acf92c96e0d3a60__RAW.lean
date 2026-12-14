import CannasHarness.Chapter24ActualFirstWindowMomentLevel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24ActualFirstLevel

namespace CannasRaw24FirstLevel

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (Subtype.val : N → G))

theorem literalFirstWindowLevelGeometry
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    let dN : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
    let fN : M → C →L[ℝ] ℝ := fun x ↦ (μ x).comp dN
    let W := actualFirstWindowOpen ψ w μ hm
    let Z := {x : W // fN x.val = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (C →L[ℝ] ℝ)))
    let j : Z → M := fun x ↦ x.val.val
    letI : ChartedSpace S Z := actualFirstWindowLevelAtlas ψ w μ hm N hi
    IsManifold 𝓘(ℝ,S) ∞ Z ∧ IsEmbedding j ∧
      ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,E) ∞ j ∧
      range j = (W : Set M) ∩ fN ⁻¹' {0} ∧ μ ⁻¹' {0} ⊆ range j ∧
      ∀ p : Z,
        let J : S →L[ℝ] E := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) j p
        (Injective J ∧ J.toLinearMap.range =
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C →L[ℝ] ℝ) fN (j p) : E →L[ℝ] (C →L[ℝ] ℝ)).toLinearMap.ker) ∧
        ∃ a : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,(C →L[ℝ] ℝ) × S) W ((C →L[ℝ] ℝ) × S) ∞,
          p.val ∈ a.source ∧ (∀ y ∈ a.source, (a y).1 = fN y.val) ∧
          (chartAt S p).source = (Subtype.val : Z → W) ⁻¹' a.source ∧
          (chartAt S p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
          (∀ q ∈ (chartAt S p).source, chartAt S p q = (a q.val).2) ∧
          (∀ v ∈ (chartAt S p).target, j ((chartAt S p).symm v) = (a.symm (0,v)).val) := by
  obtain ⟨hA,hB,hS,hI,hD⟩ := actual_firstWindowLevel_geometry ψ w μ hm N hi
  exact ⟨hA,hB,hS,hI,originalZero_subset_actualFirstWindowLevel ψ w μ hm N hf,
    fun p ↦ ⟨hD p,actual_firstWindowLevel_local_split ψ w μ hm N hi p⟩⟩

#print axioms literalFirstWindowLevelGeometry
end CannasRaw24FirstLevel

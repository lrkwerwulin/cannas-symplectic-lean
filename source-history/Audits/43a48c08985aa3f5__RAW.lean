import CannasHarness.Chapter24ActualFirstOrbitVerticalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitVerticalKernelRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstOrbitSmoothAtlas Ch30ActualSliceLevelAtlas
open Ch24ActualFirstOrbitVerticalKernel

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
  (hN : IsClosed (N : Set G))

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Literal quotient constructor, the literal lifted N action and its
actual derivative at 1, and the actual radical before descent. -/
theorem literalFirstOrbitVerticalKernelAndRadical :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := Quotient (MulAction.orbitRel N L)
    let q : L → Q := Quotient.mk (MulAction.orbitRel N L)
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    ∀ p : L,
      let dp : K →L[ℝ] F := mfderiv IK 𝓘(ℝ,F) q p
      let gen : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
      dp.ker = gen.range ∧
        {u : K | ∀ v : K, Form.eval₂ (actualFirstLevelForm ψ w μ hm N hi) p u v = 0} = (dp.ker : Set K) := by
  letI := A
  dsimp only
  intro p
  exact ⟨actual_firstOrbitProjection_mfderiv_ker ψ w μ hm N hi hN p,
    actual_firstOrbitProjection_actual_form_radical ψ w μ hm N hi hN p⟩

#print axioms literalFirstOrbitVerticalKernelAndRadical
end CannasHarness.Smooth.Ch24ActualFirstOrbitVerticalKernelRaw

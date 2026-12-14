import CannasHarness.Chapter24ActualFirstReducedTwoFormLocal

/-! An actual lift through the exact first-level projection near
each point of a canonical chart target, via the genuine local section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitInverseChartLift



open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitBasicComparisons
open Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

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

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

local notation "r" => actualFirstOrbitRepresentative ψ w μ hm N hi
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN
local notation "σ" => actualFirstOrbitChartSection ψ w μ hm N hi hN

/-- Around any point of any existing canonical chart target, the
old native section gives an actual coordinate-local lift of that
same inverse chart. Extending outside the open set is irrelevant. -/
theorem actual_firstOrbit_inverseChart_nativeLift (q : Q) (y : F) :
    letI := A
    letI := AQ
    y ∈ (chartAt F q).target →
      ∃ (U : Opens F) (f : F → L), y ∈ (U : Set F) ∧ (U : Set F) ⊆ (chartAt F q).target ∧
        ContMDiffOn IF IK ∞ f (U : Set F) ∧ EqOn (π₀ ∘ f) (chartAt F q).symm (U : Set F) := by
  letI := A
  letI := AQ
  letI : IsManifold IF ∞ Q := actualFirstOrbitIsManifold ψ w μ hm N hi hN
  intro hy
  let e := chartAt F q
  let p : L := r (e.symm y)
  have hp : π₀ p = e.symm y := actual_firstOrbitRepresentative_projection ψ w μ hm N hi (e.symm y)
  have hyO : e.symm y ∈ (O p : Set Q) := hp ▸ actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  let U : Opens F :=
    ⟨e.target ∩ e.symm ⁻¹' (O p : Set Q),e.isOpen_inter_preimage_symm (O p).isOpen⟩
  let j : U → O p := fun x ↦ ⟨e.symm x.val,x.property.2⟩
  have hj : ContMDiff IF IF ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff (O p) j).mp
    intro x
    have hx : x.val ∈ e.target := x.property.1
    have he : ContMDiffAt IF IF ∞ (e.symm : F → Q) x.val :=
      (contMDiffOn_chart_symm x.val hx).contMDiffAt (e.open_target.mem_nhds hx)
    exact contMDiffAt_subtype_iff.mpr he
  let τ : O p → L := σ p (1 : N)
  have hτ : ContMDiff IF IK ∞ τ := actual_firstOrbitChartSection_smooth ψ w μ hm N hi hN p 1
  let i : U → F := Subtype.val
  have hiU : Injective i := Subtype.val_injective
  let f : F → L := Function.extend i (τ ∘ j) (fun _ ↦ p)
  have hval : f ∘ i = τ ∘ j :=
    funext (hiU.extend_apply (τ ∘ j) (fun _ ↦ p))
  have hf : ContMDiff IF IK ∞ (f ∘ i) := hval.symm ▸ hτ.comp hj
  refine ⟨U,f,⟨hy,hyO⟩,fun _ hz ↦ hz.1,?_,?_⟩
  · intro z hz
    exact (contMDiffAt_subtype_iff.mp (hf (⟨z,hz⟩ : U))).contMDiffWithinAt
  · intro z hz
    have hEq : f z = τ (j ⟨z,hz⟩) :=
      hiU.extend_apply (τ ∘ j) (fun _ ↦ p) (⟨z,hz⟩ : U)
    change π₀ (f z) = e.symm z
    rw [hEq]
    exact actual_firstOrbitChartSection_rightInverse ψ w μ hm N hi hN p 1 (j ⟨z,hz⟩)

#print axioms actual_firstOrbit_inverseChart_nativeLift
end CannasHarness.Smooth.Ch24ActualFirstOrbitInverseChartLift

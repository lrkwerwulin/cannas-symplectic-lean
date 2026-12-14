import CannasHarness.Chapter24ActualFirstOrbitProjectionSurjective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Cannas §24.3 b010: the genuine vertical tangent is exactly
the range of the original lifted N orbit generator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitVerticalKernel

open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitProjectionSurjective
open Ch24ActualOrbitPatchProjection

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

local notation "IC" => 𝓘(ℝ,C)

theorem actual_firstOrbitProjection_constantAlongOrbit (p : L) :
    letI := A
    π₀ ∘ (fun n : N ↦ (aN).action n p) = fun _ : N ↦ π₀ p := by
  letI := A
  funext n
  exact (nativeActionOrbitProjection_eq_iff aN ((aN).action n p) p).mpr ⟨n,rfl⟩

/-- Differentiating the actual constant-in-the-orbit composite
produces precisely the actual original generator under dπ. -/
theorem actual_firstOrbitProjection_mfderiv_comp_generator (p : L) :
    letI := A
    letI := AQ
    ((mfderiv IK IF π₀ p : K →L[ℝ] F).comp (S p)) = 0 := by
  letI := A
  letI := AQ
  let β : N → L := fun n ↦ (aN).action n p
  have hβ : ContMDiff IC IK ∞ β := (aN).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hβ₁ : β 1 = p := (aN).one p
  have hπ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hd := mfderiv_comp (I := IC) (I' := IK) (I'' := IF) (1 : N)
    (hπ.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
  have hconst : π₀ ∘ β = fun _ : N ↦ π₀ p :=
    actual_firstOrbitProjection_constantAlongOrbit ψ w μ hm N hi p
  rw [hconst,mfderiv_const,hβ₁] at hd
  exact hd.symm

/-- In the actual first-level tangent K at p, the kernel of the
actual dπ and range of the actual identity-based N differential
are the same real subspace. -/
theorem actual_firstOrbitProjection_mfderiv_ker (p : L) :
    letI := A
    letI := AQ
    (mfderiv IK IF π₀ p : K →L[ℝ] F).ker = (S p).range := by
  letI := A
  letI := AQ
  let dp : K →L[ℝ] F := mfderiv IK IF π₀ p
  let gen : C →L[ℝ] K := S p
  have hc : dp.comp gen = 0 :=
    actual_firstOrbitProjection_mfderiv_comp_generator ψ w μ hm N hi hN p
  have hle : gen.range ≤ dp.ker := by
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun hc v
  have hGen : Injective gen := actual_firstLevel_generator_injective ψ w μ hm N hi p
  have hK : Module.finrank ℝ C ≤ Module.finrank ℝ K :=
    LinearMap.finrank_le_finrank_of_injective (f := gen.toLinearMap) hGen
  have hgenRank : Module.finrank ℝ gen.range = Module.finrank ℝ C :=
    (LinearEquiv.ofInjective gen.toLinearMap hGen).finrank_eq.symm
  have hπ : Surjective dp := actual_firstOrbitProjection_mfderiv_surjective ψ w μ hm N hi hN p
  have hR : dp.range = ⊤ := LinearMap.range_eq_top.mpr hπ
  have hRank : Module.finrank ℝ dp.range + Module.finrank ℝ dp.ker = Module.finrank ℝ K :=
    dp.toLinearMap.finrank_range_add_finrank_ker
  rw [hR,finrank_top] at hRank
  have hF : Module.finrank ℝ F = Module.finrank ℝ K - Module.finrank ℝ C :=
    finrank_euclideanSpace_fin
  have hn : Module.finrank ℝ dp.ker = Module.finrank ℝ C := by omega
  exact (Submodule.eq_of_le_of_finrank_le hle (hn.trans hgenRank.symm).le).symm

/-- The actual earlier form has its radical equal to the true
vertical tangent, before constructing or descending any form. -/
theorem actual_firstOrbitProjection_actual_form_radical (p : L) :
    letI := A
    letI := AQ
    let dp : K →L[ℝ] F := mfderiv IK IF π₀ p
    {u : K | ∀ v : K, Form.eval₂ (actualFirstLevelForm ψ w μ hm N hi) p u v = 0} = (dp.ker : Set K) := by
  letI := A
  letI := AQ
  let dp : K →L[ℝ] F := mfderiv IK IF π₀ p
  have h : dp.ker = (S p).range := actual_firstOrbitProjection_mfderiv_ker ψ w μ hm N hi hN p
  have hh := congrArg (fun P : Submodule ℝ K ↦ (P : Set K)) h
  have hr : ((S p).range : Set K) = Set.range (S p) := by
    rw [LinearMap.coe_range,ContinuousLinearMap.range_toLinearMap]
  exact (actual_firstLevel_form_radical ψ w μ hm N hi p).trans (hr.symm.trans hh.symm)

#print axioms actual_firstOrbitProjection_constantAlongOrbit
#print axioms actual_firstOrbitProjection_mfderiv_comp_generator
#print axioms actual_firstOrbitProjection_mfderiv_ker
#print axioms actual_firstOrbitProjection_actual_form_radical
end CannasHarness.Smooth.Ch24ActualFirstOrbitVerticalKernel

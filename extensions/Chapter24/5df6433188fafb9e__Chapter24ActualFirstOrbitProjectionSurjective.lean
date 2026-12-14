import CannasHarness.Chapter24ActualFirstOrbitProjectionSmooth

/-! The literal Cannas first projection has surjective actual
manifold differential everywhere. The local computation uses the
same saturated product and no replacement atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionSurjective

open Ch24ActualFirstLevel Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas
open Ch24ActualFirstOrbitProjectionSmooth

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
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

theorem actual_firstOrbitProjection_coordinate_mfderiv_surjective (p : L) :
    letI := A
    Surjective (mfderiv IK IF ((c p : Q → F) ∘ π₀) p) := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  have he := actual_firstOrbitProjection_patch ψ w μ hm N hi hN p
  have hmem : p ∈ π₀ ⁻¹' (c p).source :=
    actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  have hp : p ∈ (s.R : Set L) := he.1 ▸ hmem
  let z : s.R := ⟨p,hp⟩
  let i : s.R → L := Subtype.val
  let f : L → F := (c p : Q → F) ∘ π₀
  have hEq : f ∘ i = nativeNormalizedOrbitReadout s.B s.R s.product (Euc p) := funext he.2
  have hs : Surjective (mfderiv IK IF (f ∘ i) z) := by
    rw [hEq]
    exact native_normalizedOrbitReadout_mfderiv_surjective s.B s.R s.product (Euc p) z
  have hi₀ : ContMDiff IK IK ∞ i := contMDiff_subtype_val
  have hf : ContMDiffAt IK IF ∞ f p :=
    actual_firstOrbitProjection_coordinate_smoothAt ψ w μ hm N hi hN p
  have hchain : (mfderiv IK IF (f ∘ i) z : K →L[ℝ] F) =
      (mfderiv IK IF f p).comp (mfderiv IK IK i z) :=
    mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hi₀.mdifferentiableAt (by simp))
  intro v
  obtain ⟨u,hu⟩ := hs v
  have h' := (DFunLike.congr_fun hchain u).symm.trans hu
  exact ⟨mfderiv IK IK i z u,h'⟩

/-- Every point of the true first-window level has the true
surjective quotient differential, proved in the original atlas. -/
theorem actual_firstOrbitProjection_mfderiv_surjective :
    letI := A
    letI := AQ
    ∀ p : L, Surjective (mfderiv IK IF π₀ p) := by
  letI := A
  letI := AQ
  intro p
  let γ := c p
  have hc : γ ∈ IsManifold.maximalAtlas IF ∞ Q :=
    actual_firstOrbitCommonChart_mem_maximalAtlas ψ w μ hm N hi hN p
  have hp : π₀ p ∈ γ.source :=
    actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  have hγ : γ.MDifferentiable IF IF :=
    ⟨fun _ hz ↦ (contMDiffOn_of_mem_maximalAtlas hc _ hz).mdifferentiableWithinAt (by simp),
     fun _ hz ↦ (contMDiffOn_symm_of_mem_maximalAtlas hc _ hz).mdifferentiableWithinAt (by simp)⟩
  have hπ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hchain :
      (mfderiv IK IF ((γ : Q → F) ∘ π₀) p : K →L[ℝ] F) =
        (mfderiv IF IF (γ : Q → F) (π₀ p)).comp (mfderiv IK IF π₀ p) :=
    mfderiv_comp p (hγ.mdifferentiableAt hp) (hπ.mdifferentiableAt (by simp))
  have hs : Surjective (mfderiv IK IF ((γ : Q → F) ∘ π₀) p) :=
    actual_firstOrbitProjection_coordinate_mfderiv_surjective ψ w μ hm N hi hN p
  intro v
  obtain ⟨u,hu⟩ := hs (mfderiv IF IF (γ : Q → F) (π₀ p) v)
  have h' := (DFunLike.congr_fun hchain u).symm.trans hu
  exact ⟨u,hγ.mfderiv_injective hp h'⟩

#print axioms actual_firstOrbitProjection_coordinate_mfderiv_surjective
#print axioms actual_firstOrbitProjection_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionSurjective


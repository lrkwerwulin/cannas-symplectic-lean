import CannasHarness.Chapter24ActualOrbitPatchTransition

/-! Cannas §24.3 b010: genuine local coordinate covers of the actual
restricted first-level orbit quotient, before any global smooth atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelOrbitChart

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedInverseWindow Ch24ActualFirstLevelSaturatedDiffeomorph
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitPatchCoordinates Ch30ActualSliceLevelAtlas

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

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi

/-- The exact orbit quotient of the actual original first-window
level by its actual subgroup action. Not replaced by any parameter. -/
abbrev NativeFirstLevelOrbitQuotient :=
  letI := A
  NativeActionOrbitQuotient aN

local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi

def actualFirstLevelOrbitProjection : L → Q := by
  letI := A
  exact nativeActionOrbitProjection aN

local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi

theorem actual_firstLevel_orbitProjection_openQuotient : IsOpenQuotientMap π₀ := by
  letI := A
  exact nativeActionOrbitProjection_openQuotient aN

/-- A chart about the actual class of p, on the actual quotient.
Its inverse coordinate is literally the class of the original
transverse unit representative. -/
theorem actual_firstLevel_orbitChart_at (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C N V
    let T := (actualSliceComplement (S p)).subtypeL
    ∃ (B : Opens V) (R : Opens L)
      (d : Diffeomorph 𝓘(ℝ,C × V) IK (nativeSaturatedProductDomain (H := N) B) R ∞)
      (c : NativeOrbitPatchChart aN B R d.toHomeomorph),
      (0 : V) ∈ (B : Set V) ∧ π₀ p ∈ c.chart.source ∧
      (∀ n : N, (aN).action n '' (R : Set L) = R) ∧
      ∀ v : B, c.chart.symm v.val = π₀ (nativeSliceParameter p T v.val) := by
  letI := A
  let V := actualSliceComplement (S p)
  letI := nativeActionSliceProductCharts C N V
  let T := (actualSliceComplement (S p)).subtypeL
  obtain ⟨B,R,d,h0,hp,hR,hd,hInv⟩ :=
    actual_firstLevel_saturated_diffeomorph ψ w μ hm N hi hN p
  have hEq (n : N) (z : nativeSaturatedProductDomain (H := N) B) :
      (d (nativeOrbitProductLeft B n z)).val = (aN).action n (d z).val := by
    exact (hd (nativeOrbitProductLeft B n z)).trans
      (((aN).mul n z.val.1 (nativeSliceParameter p T z.val.2)).trans
        (congrArg ((aN).action n) (hd z).symm))
  let c := nativeOrbitPatchChartOfProduct aN B R d.toHomeomorph hEq ⟨⟨0,h0⟩⟩
  have hc : π₀ p ∈ c.chart.source := by
    rw [c.source_eq]
    exact ⟨p,hp,rfl⟩
  refine ⟨B,R,d,c,h0,hc,hInv,?_⟩
  intro v
  have hσ : (d (nativeOrbitUnit (H := N) B v)).val = nativeSliceParameter p T v.val :=
    (hd (nativeOrbitUnit B v)).trans ((aN).one (nativeSliceParameter p T v.val))
  exact (c.inverse_coordinate v).trans (congrArg π₀ hσ)

/-- These precise open-partial charts cover every class of the
actual quotient, by surjectivity of the actual orbit projection. -/
theorem actual_firstLevel_orbitCharts_cover (hN : IsClosed (N : Set G)) (y : Q) :
    letI := A
    ∃ p : L,
      let V := actualSliceComplement (S p)
      letI := nativeActionSliceProductCharts C N V
      ∃ (B : Opens V) (R : Opens L)
        (d : Diffeomorph 𝓘(ℝ,C × V) IK (nativeSaturatedProductDomain (H := N) B) R ∞)
        (c : NativeOrbitPatchChart aN B R d.toHomeomorph),
        y ∈ c.chart.source ∧ (∀ n : N, (aN).action n '' (R : Set L) = R) := by
  letI := A
  obtain ⟨p,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  obtain ⟨B,R,d,c,_,hc,hInv,_⟩ := actual_firstLevel_orbitChart_at ψ w μ hm N hi hN p
  exact ⟨p,B,R,d,c,hc,hInv⟩

#print axioms actual_firstLevel_orbitProjection_openQuotient
#print axioms actual_firstLevel_orbitChart_at
#print axioms actual_firstLevel_orbitCharts_cover
end CannasHarness.Smooth.Ch24ActualFirstLevelOrbitChart


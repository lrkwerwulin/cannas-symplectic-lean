import CannasHarness.Chapter29KernelZeroNativeTangentData

/-! Original/raw-input native smooth inclusion and TangentSpace equivL
ker(dnu), for EXACTLY the frozen actual global zero-level atlas. No
regularity, smooth-inclusion or tangent-isomorphism witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

include h0 hCompact hPrim hCharts in
/-- Merely exposes the exact already-proved actual original regularity;
not new mathematical credit and not an extra input assumption. -/
theorem actualOriginalZeroRegularity :
    ∀z : S.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S.indices z=0→
      Function.Surjective (actualKernelMomentDifferential Gamma normal S.indices z) := by
  intro z hz
  rw [← actualKernelMoment_fderiv]
  exact actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz

/-- Native TangentSpace of the EXACT old original atlas. -/
def actualOriginalZeroTangentKernelEquiv (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z≃L[ℝ]
      (actualKernelMomentDifferential Gamma normal S.indices z.val).ker :=
  actualZeroTangentKernelEquiv Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) z

theorem actualOriginalZeroInclusion_contMDiff :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) ∞
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) :=
  actualZeroInclusion_contMDiff Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)

theorem actualOriginalZeroInclusion_hasMFDerivAt
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    HasMFDerivAt 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
      ((actualKernelMomentDifferential Gamma normal S.indices z.val).ker.subtypeL.comp
        (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).toContinuousLinearMap) :=
  actualZeroInclusion_hasMFDerivAt Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) z

theorem actualOriginalZeroTangentKernelEquiv_comp_inclusion
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    (actualKernelMomentDifferential Gamma normal S.indices z.val).ker.subtypeL.comp
      (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).toContinuousLinearMap=
      mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
        (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z :=
  actualZeroTangentKernelEquiv_comp_inclusion Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) z

theorem actualOriginalZeroInclusion_mfderiv_range
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z).range=
        (actualKernelMomentDifferential Gamma normal S.indices z.val).ker :=
  actualZeroInclusion_mfderiv_range Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) z

theorem actualOriginalZeroInclusion_mfderiv_injective
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z) :=
  actualZeroInclusion_mfderiv_injective Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) z

include h0 hCompact hCharts in
/-- Same old raw-original regularity exposed, including empty cases. -/
theorem actualRawZeroRegularity [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀z : S0.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S0.indices z=0→
      Function.Surjective (actualKernelMomentDifferential Gamma normal S0.indices z) := by
  dsimp only
  intro z hz
  rw [← actualKernelMoment_fderiv]
  exact actual_raw_finite_halfspace_zero_regular Gamma normal Z0 R0 h0 bounds P hCompact hCharts hP hPrimitive z hz

theorem actualRawZeroInclusion_contMDiff [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    let B := actualRawFiniteHalfspaceKernelZeroManifold Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal S0.indices) 𝓘(ℝ,S0.indices→ℂ) ∞
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S0.indices→(S0.indices→ℂ)) := by
  dsimp only
  exact actualZeroInclusion_contMDiff Gamma normal bounds _
    (actualRawZeroRegularity Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive)

end CannasHarness.Chapter29OriginalZeroNativeTangents

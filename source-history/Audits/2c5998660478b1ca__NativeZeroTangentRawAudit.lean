import CannasHarness.Chapter29NativeLevelCharacteristicBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff Topology
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
open CannasHarness.Chapter29PredicateLevelNativeInclusion
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
namespace CannasHarness.NativeZeroTangentRaw.Generic
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} (hp : ∀x,p x↔f x=0)
  (L : {x : E // p x}→(E→L[ℝ]F))
  (C : ∀z : {x : E // p x},SmoothAmbientSubmersionChart f (L z) z.val)
  (A : ∀z : {x : E // p x},(L z).ker≃L[ℝ]H)
example : letI := predicateLevelChartedSpace hp L C A
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ (Subtype.val : {x : E // p x}→E) := predicateLevelInclusion_contMDiff hp L C A
example (z : {x : E // p x}) : letI := predicateLevelChartedSpace hp L C A
    Nonempty (TangentSpace 𝓘(ℝ,H) z≃L[ℝ](L z).ker) := ⟨predicateLevelTangentKernelEquiv hp L C A z⟩
example (z : {x : E // p x}) : letI := predicateLevelChartedSpace hp L C A
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z).range=(L z).ker :=
  predicateLevelInclusion_mfderiv_range hp L C A z
example (z : {x : E // p x}) : letI := predicateLevelChartedSpace hp L C A
    Function.Injective (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z) :=
  predicateLevelInclusion_mfderiv_injective hp L C A z
end CannasHarness.NativeZeroTangentRaw.Generic
namespace CannasHarness.NativeZeroTangentRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example : letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) ∞
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) :=
  actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    Nonempty (TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z≃L[ℝ](actualKernelMomentDifferential Gamma normal S.indices z.val).ker) :=
  ⟨actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z⟩
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    (actualKernelMomentDifferential Gamma normal S.indices z.val).ker.subtypeL.comp
      (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).toContinuousLinearMap=
      mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
        (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z :=
  actualOriginalZeroTangentKernelEquiv_comp_inclusion Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z).range=
        (actualKernelMomentDifferential Gamma normal S.indices z.val).ker :=
  actualOriginalZeroInclusion_mfderiv_range Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z) :=
  actualOriginalZeroInclusion_mfderiv_injective Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    HasMFDerivAt 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
      ((actualKernelMomentDifferential Gamma normal S.indices z.val).ker.subtypeL.comp
        (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).toContinuousLinearMap) :=
  actualOriginalZeroInclusion_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) : letI := (B0).chartedSpace
    mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
      (actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v)=actualKernelFundamental Gamma normal S.indices z.val v :=
  actualOriginalNativeFundamental_pushforward Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) : letI := (B0).chartedSpace
    HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z.val)
      (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
        (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
        (actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v)) 0 :=
  actualOriginalNativeFundamental_original_orbit_derivative Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z) : letI := (B0).chartedSpace
    (∀w : TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z,
      actualComplexStandardOmega S.indices
        (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) Subtype.val z u)
        (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) Subtype.val z w)=0) ↔
      ∃v,actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v=u :=
  actualOriginalNativeCharacteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z u
example [Fintype I] (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    let B := actualRawFiniteHalfspaceKernelZeroManifold Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal S0.indices) 𝓘(ℝ,S0.indices→ℂ) ∞
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S0.indices→(S0.indices→ℂ)) :=
  actualRawZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive
example :
    (actualKernelZeroManifoldOfRegularity Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)).chartedSpace=(B0).chartedSpace := rfl
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualKernelMomentDifferential Gamma normal S.indices z.val).ker) : letI := (B0).chartedSpace
    (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z)
      ((actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).symm v)=v := by
  letI := (B0).chartedSpace
  exact ContinuousLinearEquiv.apply_symm_apply _ v
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    Nonempty (TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z≃L[ℝ]
      (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S.indices) z.val).ker) := by
  letI := (B0).chartedSpace
  rw [actualKernelMoment_fderiv]
  exact ⟨actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z⟩
end CannasHarness.NativeZeroTangentRaw.Original
namespace CannasHarness.NativeZeroTangentRaw.SingletonJet
abbrev K0 := (ContinuousLinearMap.id ℝ ℝ).ker
def singletonC (z : {x : ℝ // x=0}) : SmoothAmbientSubmersionChart (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) z.val :=
  smoothAmbientSubmersionChart _ _ z.val contDiff_id (hasFDerivAt_id z.val) Function.surjective_id
def singletonA (_ : {x : ℝ // x=0}) : K0≃L[ℝ]K0 := ContinuousLinearEquiv.refl ℝ K0
@[reducible]
def singletonAtlas : ChartedSpace K0 {x : ℝ // x=0} :=
  predicateLevelChartedSpace (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
example : letI := singletonAtlas
    ContMDiff 𝓘(ℝ,K0) 𝓘(ℝ,ℝ) ∞ (Subtype.val : {x : ℝ // x=0}→ℝ) :=
  predicateLevelInclusion_contMDiff (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
example (z : {x : ℝ // x=0}) : letI := singletonAtlas
    (mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,ℝ) (Subtype.val : {x : ℝ // x=0}→ℝ) z).range=(ContinuousLinearMap.id ℝ ℝ).ker :=
  predicateLevelInclusion_mfderiv_range (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA z
example (z : {x : ℝ // x=0}) : letI := singletonAtlas
    Function.Injective (mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,ℝ) (Subtype.val : {x : ℝ // x=0}→ℝ) z) :=
  predicateLevelInclusion_mfderiv_injective (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA z
end CannasHarness.NativeZeroTangentRaw.SingletonJet

#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroNativeChartFamily
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroNativeCoordinateFamily
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actual_zero_native_atlas_is_same
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroInclusion_contMDiff
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroTangentKernelEquiv
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroInclusion_hasMFDerivAt
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroTangentKernelEquiv_comp_inclusion
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroInclusion_mfderiv_range
#print axioms CannasHarness.Chapter29KernelZeroNativeTangentData.actualZeroInclusion_mfderiv_injective
#print axioms CannasHarness.Chapter29NativeLevelCharacteristicBridge.actualOriginalNativeFundamental
#print axioms CannasHarness.Chapter29NativeLevelCharacteristicBridge.actualOriginalNativeFundamental_pushforward
#print axioms CannasHarness.Chapter29NativeLevelCharacteristicBridge.actualOriginalNativeCharacteristic_iff
#print axioms CannasHarness.Chapter29NativeLevelCharacteristicBridge.actualOriginalNativeFundamental_original_orbit_derivative
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroRegularity
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroTangentKernelEquiv
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroInclusion_contMDiff
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroInclusion_hasMFDerivAt
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroTangentKernelEquiv_comp_inclusion
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroInclusion_mfderiv_range
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualOriginalZeroInclusion_mfderiv_injective
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualRawZeroRegularity
#print axioms CannasHarness.Chapter29OriginalZeroNativeTangents.actualRawZeroInclusion_contMDiff
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevel_extChart_center
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateInclusion_written_eventuallyEq
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelInclusion_contMDiff
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelInclusion_hasMFDerivAt
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelInclusion_mfderiv
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelTangentKernelEquiv
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelTangentKernelEquiv_comp_inclusion
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelInclusion_mfderiv_range
#print axioms CannasHarness.Chapter29PredicateLevelNativeInclusion.predicateLevelInclusion_mfderiv_injective
#print axioms CannasHarness.NativeZeroTangentRaw.SingletonJet.singletonC
#print axioms CannasHarness.NativeZeroTangentRaw.SingletonJet.singletonA
#print axioms CannasHarness.NativeZeroTangentRaw.SingletonJet.singletonAtlas

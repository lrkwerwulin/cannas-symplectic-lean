import CannasHarness.Chapter29ActualKernelZeroNativeFlow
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
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29ActualZeroNativeOrbitCurves
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29ActualKernelZeroNativeFlow
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
namespace CannasHarness.NativeZeroOrbitsRaw.Generic
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} (hp : ∀x,p x↔f x=0)
  (L : {x : E // p x}→(E→L[ℝ]F))
  (C : ∀z : {x : E // p x},SmoothAmbientSubmersionChart f (L z) z.val)
  (A : ∀z : {x : E // p x},(L z).ker≃L[ℝ]H)
example (c : ℝ→{x : E // p x}) : letI := predicateLevelChartedSpace hp L C A
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ c↔ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t↦(c t).val) :=
  predicateLevelMap_contMDiff_iff hp L C A 𝓘(ℝ,ℝ) c
example (c : ℝ→{x : E // p x}) (hc : ContDiff ℝ ∞ (fun t↦(c t).val)) :
    letI := predicateLevelChartedSpace hp L C A
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ c :=
  predicateLevelMap_contMDiff hp L C A 𝓘(ℝ,ℝ) c hc.contMDiff
example (c : ℝ→{x : E // p x}) (hc : ContDiff ℝ ∞ (fun t↦(c t).val))
    (t : ℝ) (d : E) (hd : HasDerivAt (fun t↦(c t).val) d t) (hL : L (c t) d=0) :
    letI := predicateLevelChartedSpace hp L C A
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,H) c t
      (ContinuousLinearMap.toSpanSingleton ℝ ((predicateLevelTangentKernelEquiv hp L C A (c t)).symm ⟨d,hL⟩)) :=
  predicateLevelCurve_hasMFDerivAt hp L C A c hc t d hd hL
end CannasHarness.NativeZeroOrbitsRaw.Generic
namespace CannasHarness.NativeZeroOrbitsRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "H" => ActualKernelLevelModel Gamma normal S.indices
local notation "c" => actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices
local notation "X" => actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "Dg" => actualOriginalFixedKernelDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) : letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ (c z v) :=
  actualOriginalZeroOrbitCurve_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) : letI := (B0).chartedSpace
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,H) (c z v) t (ContinuousLinearMap.toSpanSingleton ℝ (X (c z v t) v)) :=
  actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v t
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) : letI := (B0).chartedSpace
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,H) (c z v) 0 (ContinuousLinearMap.toSpanSingleton ℝ (X z v)) := by
  letI := (B0).chartedSpace
  have h := actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v 0
  rw [actualKernelZeroOrbitCurve_zero] at h
  exact h
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) : letI := (B0).chartedSpace
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,H) (c z v) t=ContinuousLinearMap.toSpanSingleton ℝ (X (c z v t) v) := by
  letI := (B0).chartedSpace
  exact (actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v t).mfderiv
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) : letI := (B0).chartedSpace
    mfderiv 𝓘(ℝ,H) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) (c z v t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,H) (c z v) t (1 : ℝ))=
        actualKernelFundamental Gamma normal S.indices (c z v t).val v := by
  letI := (B0).chartedSpace
  have h := (actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v t).mfderiv
  rw [h]
  change mfderiv 𝓘(ℝ,H) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) (c z v t)
    ((1 : ℝ)•X (c z v t) v)=_
  rw [one_smul]
  exact actualOriginalNativeFundamental_pushforward Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts (c z v t) v
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) : letI := (B0).chartedSpace
    Nonempty (Z≃ₘ⟮𝓘(ℝ,H),𝓘(ℝ,H)⟯Z) := ⟨Dg g⟩
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) : letI := (B0).chartedSpace
    (Dg g z).val=g.val•z.val := actualOriginalFixedKernelDiffeomorph_value Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts g z
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) : letI := (B0).chartedSpace
    ((Dg g).symm z).val=g.val⁻¹•z.val := actualOriginalFixedKernelDiffeomorph_inverse_value Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts g z
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) : letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (Dg g) := by
  letI := (B0).chartedSpace
  exact (Dg g).contMDiff
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) : letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (Dg g).symm := by
  letI := (B0).chartedSpace
  exact (Dg g).symm.contMDiff
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) : letI := (B0).chartedSpace
    (Dg g).symm (Dg g z)=z := by
  letI := (B0).chartedSpace
  exact (Dg g).symm_apply_apply z
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) : letI := (B0).chartedSpace
    Dg g ((Dg g).symm z)=z := by
  letI := (B0).chartedSpace
  exact (Dg g).apply_symm_apply z
example (z : Z) : letI := (B0).chartedSpace
    Dg 1 z=z := by
  letI := (B0).chartedSpace
  exact actualKernelZeroRotation_one Gamma normal bounds S.indices z
example (g h : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) : letI := (B0).chartedSpace
    Dg (g*h) z=Dg g (Dg h z) := by
  letI := (B0).chartedSpace
  exact actualKernelZeroRotation_mul Gamma normal bounds S.indices g.val h.val z
example (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) : letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,H)) 𝓘(ℝ,H) ∞ (fun p : ℝ×Z↦c p.2 v p.1) :=
  actualOriginalZeroFlow_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts v
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t r : ℝ) : letI := (B0).chartedSpace
    c z v (t+r)=c (c z v r) v t := by
  letI := (B0).chartedSpace
  exact actualKernelZeroOrbitCurve_add Gamma normal bounds Z0 R0 h0 S.indices z v t r
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) : letI := (B0).chartedSpace
    c z v t=Dg (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 S.indices v t) z :=
  actualOriginalZeroOrbitCurve_fixed_diffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v t
example (z : Z) (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,H) z) : letI := (B0).chartedSpace
    (∀w : TangentSpace 𝓘(ℝ,H) z,actualComplexStandardOmega S.indices
      (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,S.indices→ℂ) Subtype.val z u)
      (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,S.indices→ℂ) Subtype.val z w)=0)↔
      ∃v,HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,H) (c z v) 0 (ContinuousLinearMap.toSpanSingleton ℝ u) :=
  actualOriginalNativeCharacteristic_iff_orbit_derivative Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z u
example (z : Z) (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) : letI := (B0).chartedSpace
    actualRestrictedKernelMoment Gamma normal bounds S.indices (c z v t).val=0 := by
  letI := (B0).chartedSpace
  exact (c z v t).property
example : (actualKernelZeroManifoldOfRegularity Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)).chartedSpace=(B0).chartedSpace := rfl
end CannasHarness.NativeZeroOrbitsRaw.Original
namespace CannasHarness.NativeZeroOrbitsRaw.Singleton
abbrev K0 := (ContinuousLinearMap.id ℝ ℝ).ker
def singletonC (z : {x : ℝ // x=0}) : SmoothAmbientSubmersionChart (fun x : ℝ↦x) (ContinuousLinearMap.id ℝ ℝ) z.val :=
  smoothAmbientSubmersionChart _ _ z.val contDiff_id (hasFDerivAt_id z.val) Function.surjective_id
def singletonA (_ : {x : ℝ // x=0}) : K0≃L[ℝ]K0 := ContinuousLinearEquiv.refl ℝ K0
@[reducible]
def singletonAtlas : ChartedSpace K0 {x : ℝ // x=0} :=
  predicateLevelChartedSpace (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
example : letI := singletonAtlas
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,K0) ∞ (fun _t : ℝ↦(⟨0,rfl⟩ : {x : ℝ // x=0})) :=
  predicateLevelMap_contMDiff (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
    𝓘(ℝ,ℝ) _ contDiff_const.contMDiff
example (t : ℝ) : letI := singletonAtlas
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,K0) (fun _t : ℝ↦(⟨0,rfl⟩ : {x : ℝ // x=0})) t
      (ContinuousLinearMap.toSpanSingleton ℝ (0 : K0)) := by
  letI := singletonAtlas
  exact predicateLevelCurve_hasMFDerivAt (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
    (fun _t : ℝ↦(⟨0,rfl⟩ : {x : ℝ // x=0})) contDiff_const t 0 (hasDerivAt_const t 0) rfl
end CannasHarness.NativeZeroOrbitsRaw.Singleton

#print axioms CannasHarness.Chapter29ActualKernelZeroNativeFlow.actualKernelAmbientFlow_contDiff
#print axioms CannasHarness.Chapter29ActualKernelZeroNativeFlow.actualKernelZeroOrbitCurve_add
#print axioms CannasHarness.Chapter29ActualKernelZeroNativeFlow.actualOriginalZeroOrbitCurve_fixed_diffeomorph
#print axioms CannasHarness.Chapter29ActualKernelZeroNativeFlow.actualOriginalZeroFlow_contMDiff
#print axioms CannasHarness.Chapter29ActualKernelZeroNativeFlow.actualOriginalNativeCharacteristic_iff_orbit_derivative
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualZeroRotation_moment_invariant
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotation
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotation_value
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotation_one
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotation_mul
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotationEquiv
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualAmbientRotation_contDiff
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualKernelZeroRotation_contMDiff
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualOriginalFixedKernelDiffeomorph
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualOriginalFixedKernelDiffeomorph_value
#print axioms CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph.actualOriginalFixedKernelDiffeomorph_inverse_value
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualKernelZeroOrbitCurve
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualKernelZeroOrbitCurve_value
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualKernelZeroOrbitCurve_zero
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualKernelOrbitCurve_hasDerivAt
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualOriginalZeroOrbitCurve_contMDiff
#print axioms CannasHarness.Chapter29ActualZeroNativeOrbitCurves.actualOriginalZeroOrbitCurve_hasMFDerivAt
#print axioms CannasHarness.Chapter29PredicateLevelNativeMaps.predicateLevelMap_contMDiff_iff
#print axioms CannasHarness.Chapter29PredicateLevelNativeMaps.predicateLevelMap_contMDiff
#print axioms CannasHarness.Chapter29PredicateLevelNativeMaps.predicateLevelCurve_hasMFDerivAt
#print axioms CannasHarness.NativeZeroOrbitsRaw.Singleton.singletonC
#print axioms CannasHarness.NativeZeroOrbitsRaw.Singleton.singletonA
#print axioms CannasHarness.NativeZeroOrbitsRaw.Singleton.singletonAtlas

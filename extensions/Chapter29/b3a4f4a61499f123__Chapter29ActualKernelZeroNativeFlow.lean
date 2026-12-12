import CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Actual jointly smooth real-time flow of each original native
kernel direction, with the SAME global level atlas and explicit group
law. This is NOT joint smoothness in the native kernel GROUP variable. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualKernelZeroNativeFlow
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29ActualZeroNativeOrbitCurves
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

omit [FiniteDimensional ℝ D] in
/-- Actual ambient real-time action is jointly smooth in (t,z). -/
theorem actualKernelAmbientFlow_contDiff (s : Finset I)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    ContDiff ℝ ∞ (fun p : ℝ×(s→ℂ)↦actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v p.2 p.1) := by
  apply contDiff_pi.mpr
  intro i
  simp_rw [actualKernelOrbitCurve_value]
  have hr : ContDiff ℝ ∞ (fun p : ℝ×(s→ℂ)↦((p.1*v.val i : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
  exact ((hr.mul (contDiff_const (c := Complex.I))).cexp).mul
    ((contDiff_apply ℝ ℂ i).comp contDiff_snd)

omit [FiniteDimensional ℝ D] in
/-- Exact original one-parameter group law INSIDE the zero level. -/
theorem actualKernelZeroOrbitCurve_add (s : Finset I)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t r : ℝ) :
    actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 s z v (t+r)=
      actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 s
        (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 s z v r) v t := by
  apply Subtype.ext
  change (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v (t+r)).val•z.val=
    (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).val•
      ((actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v r).val•z.val)
  rw [actualOriginalKernelOneParameter_add]
  exact mul_smul _ _ _

/-- Actual time-t map equals the actual fixed ORIGINAL kernel-element
diffeomorphism pointwise, not just a homeomorphic substitute. -/
theorem actualOriginalZeroOrbitCurve_fixed_diffeomorph
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v t=
      actualOriginalFixedKernelDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
        (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 S.indices v t) z := rfl

/-- True joint smoothness in real time and the actual zero-level
point, using the product of the unchanged original level atlas. -/
theorem actualOriginalZeroFlow_contMDiff
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices))
      𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞
      (fun p : ℝ×ActualOriginalKernelZeroLevel Gamma normal bounds S.indices↦
        actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices p.2 v p.1) := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  have hi := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have ha := (actualKernelAmbientFlow_contDiff Gamma normal Z0 R0 h0 S.indices v).contMDiff.comp
    (contMDiff_fst.prodMk_space (hi.comp contMDiff_snd))
  exact predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun q↦actualKernelMomentDifferential Gamma normal S.indices q.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)) _ _ ha

/-- Every native characteristic direction is exactly an actual native
level-valued kernel orbit velocity, and conversely. This strengthens
the old ambient-only orbit assertion with true HasMFDerivAt. -/
theorem actualOriginalNativeCharacteristic_iff_orbit_derivative
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (u : let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
      letI := B.chartedSpace
      TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    (∀w : TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z,
      actualComplexStandardOmega S.indices
        (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) Subtype.val z u)
        (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ) Subtype.val z w)=0) ↔
      ∃v,HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices)
        (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v) 0
        (ContinuousLinearMap.toSpanSingleton ℝ u) := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  dsimp only
  have hchar := actualOriginalNativeCharacteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z u
  dsimp only at hchar
  refine hchar.trans ?_
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v,?_⟩
    have h := actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v 0
    rw [actualKernelZeroOrbitCurve_zero] at h
    exact h
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    have h := actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v 0
    rw [actualKernelZeroOrbitCurve_zero] at h
    have he := hasMFDerivAt_unique h hv
    have he1 := congrArg (fun l↦l (1 : ℝ)) he
    change (1 : ℝ)•(actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v)=(1 : ℝ)•u at he1
    simpa only [one_smul] using he1

end CannasHarness.Chapter29ActualKernelZeroNativeFlow

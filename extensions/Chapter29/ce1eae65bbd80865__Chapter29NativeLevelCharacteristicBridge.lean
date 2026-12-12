import CannasHarness.Chapter29OriginalZeroNativeTangents
import CannasHarness.Chapter29ActualNormalKernelOneParameter

/-! Characteristic directions in the TRUE native TangentSpace of the
EXACT old level atlas, with actual original kernel orbit derivatives
pushed through the true inclusion. No global form/quotient assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29KernelLevelCharacteristic
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

def actualOriginalNativeFundamental (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) z := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  exact (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).symm
    ⟨actualKernelFundamental Gamma normal S.indices z.val v,actual_kernel_fundamental_tangent Gamma normal S.indices z.val v⟩

/-- The TRUE native inclusion derivative sends the constructed tangent
vector to the literal original diagonal generator i*v*z. -/
theorem actualOriginalNativeFundamental_pushforward
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
      (actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v)=
        actualKernelFundamental Gamma normal S.indices z.val v := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  dsimp only
  rw [← actualOriginalZeroTangentKernelEquiv_comp_inclusion]
  change (((actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z)
    ((actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).symm
      ⟨actualKernelFundamental Gamma normal S.indices z.val v,actual_kernel_fundamental_tangent Gamma normal S.indices z.val v⟩)) : S.indices→ℂ)=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Radical of the actual inclusion-pullback tensor on the NATIVE
TangentSpace equals the actual original kernel fundamental directions.
This uses true mfderiv range/injectivity, not a formal tangent symbol. -/
theorem actualOriginalNativeCharacteristic_iff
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
      ∃v,actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v=u := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  let j := mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
    (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
  have hRange := actualOriginalZeroInclusion_mfderiv_range Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
  have hInj := actualOriginalZeroInclusion_mfderiv_injective Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
  constructor
  · intro hu
    have hOrth : ∀w : S.indices→ℂ,actualKernelMomentDifferential Gamma normal S.indices z.val w=0→
        actualComplexStandardOmega S.indices (j u) w=0 := by
      intro w hw
      have hwR : w∈j.range := by rw [hRange];exact hw
      obtain ⟨a,rfl⟩ := hwR
      exact hu a
    obtain ⟨v,hv⟩ := (actual_moment_kernel_symplectic_orthogonal Gamma normal S.indices z.val (j u)).mp hOrth
    refine ⟨v,hInj ?_⟩
    rw [actualOriginalNativeFundamental_pushforward]
    exact hv
  · rintro ⟨v,rfl⟩ w
    rw [actualOriginalNativeFundamental_pushforward,actual_kernel_hamiltonian_identity]
    have hwK : j w∈(actualKernelMomentDifferential Gamma normal S.indices z.val).ker := by
      rw [← hRange]
      exact ⟨w,rfl⟩
    have h0 : actualKernelMomentDifferential Gamma normal S.indices z.val (j w)=0 := hwK
    change actualKernelMomentDifferential Gamma normal S.indices z.val (j w) v=0
    rw [h0]
    rfl

/-- Actual original kernel orbit derivative equals the pushforward of
this native tangent vector. This asserts ambient HasDerivAt, NOT a
new native HasMFDerivAt theorem for the level-valued orbit curve. -/
theorem actualOriginalNativeFundamental_original_orbit_derivative
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z.val)
      (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,S.indices→ℂ)
        (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) z
        (actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v)) 0 := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  dsimp only
  rw [actualOriginalNativeFundamental_pushforward]
  exact actualKernelOrbitCurve_hasDerivAt_zero Gamma normal Z0 R0 h0 S.indices v z.val

end CannasHarness.Chapter29NativeLevelCharacteristicBridge

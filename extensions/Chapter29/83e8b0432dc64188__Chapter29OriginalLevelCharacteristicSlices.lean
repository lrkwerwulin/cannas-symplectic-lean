import CannasHarness.Chapter29ActualNormalKernelOneParameter
import CannasHarness.Chapter29KernelLevelCharacteristic
import CannasHarness.Chapter29OriginalKernelLevelLocalCharts

/-! The computed characteristic space is the tangent/radical of the
ACTUAL native local embedded level slice, not a formal replacement.
No global level manifold or smooth quotient instance is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29OriginalLevelCharacteristicSlices
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29KernelLevelCharacteristic
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter29OriginalKernelLevelLocalCharts
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- True tangent-image equality for the ORIGINAL zero-level local
parametrization constructed by IFT, not an assumed tangent statement. -/
theorem actual_original_slice_tangent_range (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    (fderiv ℝ (zeroFiberParam
      (actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)) 0).range=
        (actualKernelMomentDifferential Gamma normal S.indices z).ker := by
  rw [(zeroFiberParam_center_jet
    (actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)
    ((actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices z).mpr hz)).hasFDerivAt.fderiv]
  exact Submodule.range_subtype _

omit [FiniteDimensional ℝ D] in
/-- Every characteristic tangent is the actual identity derivative of
an ORIGINAL native normal-kernel orbit curve, staying in the literal
zero level for ALL real times. No subgroup-Lie or global level atlas
witness is introduced. -/
theorem actual_original_characteristic_realized_by_kernel_curve (z u : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0)
    (hu : u∈actualKernelLevelCharacteristic Gamma normal S.indices z) :
    ∃v : (actualOriginalRealNormalMap Gamma normal S.indices).ker,
      HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z) u 0 ∧
        ∀t : ℝ,actualRestrictedKernelMoment Gamma normal bounds S.indices
          (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z t)=0 := by
  rw [actual_kernel_characteristic_eq_fundamental_range] at hu
  obtain ⟨v,rfl⟩ := hu
  refine ⟨v,actualKernelOrbitCurve_hasDerivAt_zero Gamma normal Z0 R0 h0 S.indices v z,?_⟩
  intro t
  rw [actualKernelOrbitCurve_moment_invariant,hz]

omit [FiniteDimensional ℝ D] in
/-- Literal restriction to actual local tangent vectors: radical =
actual original kernel fundamental directions, with no coisotropic or
characteristic-space hypothesis. -/
theorem actual_original_tangent_radical_iff (z : S.indices→ℂ)
    (u : (actualKernelMomentDifferential Gamma normal S.indices z).ker) :
    (∀w : (actualKernelMomentDifferential Gamma normal S.indices z).ker,
      actualComplexStandardOmega S.indices u.val w.val=0) ↔
        ∃v : (actualOriginalRealNormalMap Gamma normal S.indices).ker,
          actualKernelFundamental Gamma normal S.indices z v=u.val := by
  apply Iff.trans ?_ (actual_moment_kernel_symplectic_orthogonal Gamma normal S.indices z u.val)
  constructor
  · intro h w hw
    exact h ⟨w,hw⟩
  · intro h w
    exact h w.val w.property

include h0 hCompact hPrim hCharts in
theorem actual_original_zero_tangent_rank_nullity (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal S.indices z).ker+
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal S.indices).ker=
        Module.finrank ℝ (S.indices→ℂ) := by
  apply actual_moment_kernel_finrank_of_surjective
  rw [← actualKernelMoment_fderiv]
  exact CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_original_zero_level_fderiv_surjective
    Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz

end CannasHarness.Chapter29OriginalLevelCharacteristicSlices

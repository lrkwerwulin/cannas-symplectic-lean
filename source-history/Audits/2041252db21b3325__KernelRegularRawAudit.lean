import CannasHarness.Chapter29ActualKernelMomentRegularValue
import CannasHarness.Chapter29ActualKernelZeroCompact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29ActualKernelMomentRegularValue
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
namespace CannasHarness.KernelRegularRawAudit.Analytic
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)
example (z : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualContinuousKernelMoment Gamma normal bounds s z v=actualRestrictedKernelMoment Gamma normal bounds s z v :=
  actualContinuousKernelMoment_value Gamma normal bounds s z v
example (z : s→ℂ) : actualContinuousKernelMoment Gamma normal bounds s z=0 ↔
    actualRestrictedKernelMoment Gamma normal bounds s z=0 := actualContinuousKernelMoment_zero_iff Gamma normal bounds s z
example : {z : s→ℂ | actualContinuousKernelMoment Gamma normal bounds s z=0}=
    {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
  ext z
  exact actualContinuousKernelMoment_zero_iff Gamma normal bounds s z
example (z : s→ℂ) : HasFDerivAt (actualContinuousKernelMoment Gamma normal bounds s)
    (actualKernelMomentDifferential Gamma normal s z) z := actualKernelMoment_hasFDerivAt Gamma normal bounds s z
example (z : s→ℂ) : fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds s) z=
    actualKernelMomentDifferential Gamma normal s z := actualKernelMoment_fderiv Gamma normal bounds s z
example (z w : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualKernelMomentDifferential Gamma normal s z w v=
      -∑i,v.val i*((z i).re*(w i).re+(z i).im*(w i).im) :=
  actualKernelMomentDifferential_value Gamma normal s z w v
example : ContDiff ℝ ∞ (actualContinuousKernelMoment Gamma normal bounds s) :=
  actualKernelMoment_contDiff Gamma normal bounds s
example : IsClosed {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
  have h : IsClosed {z : s→ℂ | actualContinuousKernelMoment Gamma normal bounds s z=0} :=
    isClosed_eq (actualKernelMoment_contDiff Gamma normal bounds s).continuous continuous_const
  have he : {z : s→ℂ | actualContinuousKernelMoment Gamma normal bounds s z=0}=
      {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
    ext z
    exact actualContinuousKernelMoment_zero_iff Gamma normal bounds s z
  exact he ▸ h
example (z : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (hv : ∀w : s→ℂ,actualKernelMomentDifferential Gamma normal s z w v=0) (i : s) (hi : z i≠0) : v.val i=0 :=
  actual_transpose_zero_inactive_coordinates Gamma normal s z v hv i hi
end CannasHarness.KernelRegularRawAudit.Analytic
namespace CannasHarness.KernelRegularRawAudit.RealKernel
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) {m n : ℕ} (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D)
  (h0 : ∀i,(Z0 i).val=R0 i)
  (normal : I→Gamma) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ)) (s : Finset I) (q : D→L[ℝ]ℝ)
  (A : ActualActiveNormalsBasisExtension (J := Fin n) Gamma normal bounds P s q)
include Z0 R0 in
example (B : Basis (Fin n) ℤ Gamma) : n=Module.finrank ℝ D := actual_integral_basis_card_real_dimension Gamma Z0 R0 B
include h0 in
example (B : Basis (Fin n) ℤ Gamma) (i : Fin n) : actualPeriodBasisRealExtension Gamma Z0 R0 h0 B i=(B i).val :=
  actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B i
include h0 A in
example : LinearIndependent ℝ (fun i : actualActiveSupportIndices Gamma normal bounds s q ↦ (normal i.val).val) :=
  actual_active_original_normals_real_independent Gamma Z0 R0 h0 normal bounds P s q A
include h0 A in
example (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (hAway : ∀i : s,q (normal i.val).val≠bounds i.val→v.val i=0) : v=0 :=
  actual_active_supported_real_kernel_trivial Gamma Z0 R0 h0 normal bounds P s q A v hAway
include h0 A in
example (z : s→ℂ) (hq : ∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val)) :
    Function.Surjective (actualKernelMomentDifferential Gamma normal s z) :=
  actual_differential_surjective_of_constructed_active_extension Gamma normal s Z0 R0 h0 bounds P q A z hq
end CannasHarness.KernelRegularRawAudit.RealKernel
namespace CannasHarness.KernelRegularRawAudit.RawOriginal
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S.indices) z) :=
  actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualContinuousKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S.indices) z) :=
  actual_continuous_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
include h0 hCompact hCharts in
example [Fintype I] (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀z : S0.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S0.indices z=0→
      Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S0.indices) z) :=
  actual_raw_finite_halfspace_zero_regular Gamma normal Z0 R0 h0 bounds P hCompact hCharts hP hPrimitive
end CannasHarness.KernelRegularRawAudit.RawOriginal

namespace CannasHarness.KernelRegularRawAudit.Compact
open CannasHarness.Chapter29ActualKernelZeroCompact
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)
example : IsClosed {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} :=
  actual_original_kernel_zero_isClosed Gamma normal bounds s
example (P : Set (D→L[ℝ]ℝ)) (hCompact : IsCompact P)
    (hP : P=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma normal) bounds s) :
    IsCompact {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} :=
  actual_original_kernel_zero_isCompact Gamma normal bounds s P hCompact hP
end CannasHarness.KernelRegularRawAudit.Compact
#print axioms CannasHarness.Chapter29ActiveRealNormalKernel.actual_integral_basis_card_real_dimension
#print axioms CannasHarness.Chapter29ActiveRealNormalKernel.actualPeriodBasisRealExtension
#print axioms CannasHarness.Chapter29ActiveRealNormalKernel.actualPeriodBasisRealExtension_value
#print axioms CannasHarness.Chapter29ActiveRealNormalKernel.actual_active_original_normals_real_independent
#print axioms CannasHarness.Chapter29ActiveRealNormalKernel.actual_active_supported_real_kernel_trivial
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actualKernelMomentAlgebraicDifferential
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_transpose_zero_inactive_coordinates
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_differential_surjective_of_constructed_active_extension
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_original_zero_level_fderiv_surjective
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_continuous_zero_level_fderiv_surjective
#print axioms CannasHarness.Chapter29ActualKernelMomentRegularValue.actual_raw_finite_halfspace_zero_regular
#print axioms CannasHarness.Chapter29ActualKernelZeroCompact.actual_original_kernel_zero_isClosed
#print axioms CannasHarness.Chapter29ActualKernelZeroCompact.actual_original_kernel_zero_isCompact
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelDualNorm
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelDualNormedSpace
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualContinuousKernelMoment
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualContinuousKernelMoment_value
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualContinuousKernelMoment_zero_iff
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelCoordinate
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualScalarMomentDifferential
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelMomentDifferential
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualContinuousKernelMoment_sum
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualScalarMoment_hasFDerivAt
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelMoment_hasFDerivAt
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelMomentDifferential_value
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelMoment_fderiv
#print axioms CannasHarness.Chapter29NativeKernelMomentDerivative.actualKernelMoment_contDiff

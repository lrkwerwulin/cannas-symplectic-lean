import CannasHarness.Chapter29OriginalLevelCharacteristicSlices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29KernelLevelCharacteristic
open CannasHarness.Chapter29OriginalLevelCharacteristicSlices
open CannasHarness.Chapter29OriginalKernelLevelLocalCharts
open CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
namespace CannasHarness.KernelHamiltonianRaw.Tensor
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)
example (u w : s→ℂ) : actualComplexStandardOmega s u w=
    CannasHarness.Smooth.standardFormValue (actualComplexDarbouxCoordinates s u) (actualComplexDarbouxCoordinates s w) :=
  actualComplexStandardOmega_original_calibration s u w
example (u : s→ℂ) : actualComplexStandardOmega s u u=0 := actualComplexStandardOmega_alternating s u
example (u : s→ℂ) (hu : ∀w,actualComplexStandardOmega s u w=0) : u=0 := actualComplexStandardOmega_nondegenerate s u hu
example (z w : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualComplexStandardOmega s (actualKernelFundamental Gamma normal s z v) w=
      actualKernelMomentDifferential Gamma normal s z w v := actual_kernel_hamiltonian_identity Gamma normal s z w v
example (z : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    HasFDerivAt (fun x : s→ℂ ↦ actualRestrictedKernelMoment Gamma normal bounds s x v)
      (actualComplexStandardOmega s (actualKernelFundamental Gamma normal s z v)) z :=
  actual_kernel_component_hasFDerivAt Gamma normal s bounds z v
example (z : s→ℂ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualKernelMomentDifferential Gamma normal s z (actualKernelFundamental Gamma normal s z v)=0 :=
  actual_kernel_fundamental_tangent Gamma normal s z v
example (z u : s→ℂ) : (∀w,actualKernelMomentDifferential Gamma normal s z w=0→actualComplexStandardOmega s u w=0) ↔
    ∃v,actualKernelFundamental Gamma normal s z v=u := actual_moment_kernel_symplectic_orthogonal Gamma normal s z u
example (z : s→ℂ) : actualKernelLevelCharacteristic Gamma normal s z=(actualKernelFundamental Gamma normal s z).range :=
  actual_kernel_characteristic_eq_fundamental_range Gamma normal s z
example (z : s→ℂ) (hS : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    Function.Injective (actualKernelFundamental Gamma normal s z) := actual_fundamental_injective_of_moment_surjective Gamma normal s z hS
example (z : s→ℂ) (hS : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal s z).ker+
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal s).ker=Module.finrank ℝ (s→ℂ) :=
  actual_moment_kernel_finrank_of_surjective Gamma normal s z hS
end CannasHarness.KernelHamiltonianRaw.Tensor
namespace CannasHarness.KernelHamiltonianRaw.OriginalPeriods
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i) (s : Finset I)
example (x : s→ℝ) (j : Fin m) : literalRealNormalMap (actualSelectedNormalCoordinates Gamma normal Z0 s) x j=
    R0.coord j (actualOriginalRealNormalMap Gamma normal s x) := actual_real_normal_coordinate_formula Gamma normal Z0 R0 h0 s x j
example (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t : ℝ) :
    literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)
      (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).val=1 :=
  (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t).property
example (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t r : ℝ) :
    actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v (t+r)=
      actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v t*actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v r :=
  actualOriginalKernelOneParameter_add Gamma normal Z0 R0 h0 s v t r
example (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    Continuous (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v) :=
  actualOriginalKernelOneParameter_continuous Gamma normal Z0 R0 h0 s v
example (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) :
    ContDiff ℝ ∞ (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z) :=
  actualKernelOrbitCurve_contDiff Gamma normal Z0 R0 h0 s v z
example (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) :
    HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z) (actualKernelFundamental Gamma normal s z v) 0 :=
  actualKernelOrbitCurve_hasDerivAt_zero Gamma normal Z0 R0 h0 s v z
example (bounds : I→ℝ) (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) (t : ℝ) :
    actualRestrictedKernelMoment Gamma normal bounds s (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t)=
      actualRestrictedKernelMoment Gamma normal bounds s z := actualKernelOrbitCurve_moment_invariant Gamma normal Z0 R0 h0 s bounds v z t
end CannasHarness.KernelHamiltonianRaw.OriginalPeriods
namespace CannasHarness.KernelHamiltonianRaw.RawOriginal
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Injective (actualKernelFundamental Gamma normal S.indices z) :=
  actual_original_zero_fundamental_injective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelLevelCharacteristic Gamma normal S.indices z)=
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal S.indices).ker :=
  actual_original_zero_characteristic_finrank Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    (fderiv ℝ (zeroFiberParam (actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)) 0).range=
      (actualKernelMomentDifferential Gamma normal S.indices z).ker :=
  actual_original_slice_tangent_range Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
omit [FiniteDimensional ℝ D] in
example (z u : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0)
    (hu : u∈actualKernelLevelCharacteristic Gamma normal S.indices z) :
    ∃v,HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z) u 0 ∧
      ∀t,actualRestrictedKernelMoment Gamma normal bounds S.indices (actualKernelOrbitCurve Gamma normal Z0 R0 h0 S.indices v z t)=0 :=
  actual_original_characteristic_realized_by_kernel_curve Gamma normal Z0 R0 h0 bounds P S z u hz hu
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal S.indices z).ker+
      Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal S.indices).ker=Module.finrank ℝ (S.indices→ℂ) :=
  actual_original_zero_tangent_rank_nullity Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
end CannasHarness.KernelHamiltonianRaw.RawOriginal
namespace CannasHarness.KernelHamiltonianRaw.SignCalibration
def G : AddSubgroup ℝ := ⊤
def ns : Fin 1→G := fun _↦0
def ss : Finset (Fin 1) := Finset.univ
def vv : (actualOriginalRealNormalMap G ns ss).ker := ⟨fun _↦1,by simp [actualOriginalRealNormalMap,ns]⟩
def zz : ss→ℂ := fun _↦1
theorem true_negative_radial_value : actualComplexStandardOmega ss (actualKernelFundamental G ns ss zz vv) zz= -1 := by
  rw [actualComplexStandardOmega_value]
  simp_rw [actualKernelFundamental_value]
  norm_num [zz,vv,ss]
example : actualKernelMomentDifferential G ns ss zz zz vv= -1 := by
  rw [← actual_kernel_hamiltonian_identity]
  exact true_negative_radial_value
example : actualComplexStandardOmega ss (actualKernelFundamental G ns ss zz vv) zz≠
    -actualKernelMomentDifferential G ns ss zz zz vv := by
  rw [← actual_kernel_hamiltonian_identity,true_negative_radial_value]
  norm_num
end CannasHarness.KernelHamiltonianRaw.SignCalibration

#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actual_real_normal_coordinate_formula
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actual_real_normal_kernel_matrix_zero
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelExp
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelOneParameter
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelOneParameter_value
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelOneParameter_zero
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelOneParameter_add
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualOriginalKernelOneParameter_continuous
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualKernelOrbitCurve
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualKernelOrbitCurve_value
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualKernelOrbitCurve_contDiff
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualKernelOrbitCurve_hasDerivAt_zero
#print axioms CannasHarness.Chapter29ActualNormalKernelOneParameter.actualKernelOrbitCurve_moment_invariant
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega_value
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega_alternating
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega_skew
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexDarbouxCoordinates
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega_original_calibration
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualComplexStandardOmega_nondegenerate
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualKernelFundamental
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actualKernelFundamental_value
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actual_kernel_hamiltonian_identity
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actual_kernel_component_hasFDerivAt
#print axioms CannasHarness.Chapter29KernelHamiltonianTensor.actual_kernel_fundamental_tangent
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actualStandardOmegaFlat
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actualStandardOmegaFlat_injective
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actualAlgebraicMomentDifferential_ker
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_fundamental_flat_equals_moment_flip
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_moment_kernel_symplectic_orthogonal
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actualKernelLevelCharacteristic
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_kernel_characteristic_eq_fundamental_range
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_fundamental_injective_of_moment_surjective
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_moment_kernel_finrank_of_surjective
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_original_zero_fundamental_injective
#print axioms CannasHarness.Chapter29KernelLevelCharacteristic.actual_original_zero_characteristic_finrank
#print axioms CannasHarness.Chapter29OriginalLevelCharacteristicSlices.actual_original_slice_tangent_range
#print axioms CannasHarness.Chapter29OriginalLevelCharacteristicSlices.actual_original_characteristic_realized_by_kernel_curve
#print axioms CannasHarness.Chapter29OriginalLevelCharacteristicSlices.actual_original_tangent_radical_iff
#print axioms CannasHarness.Chapter29OriginalLevelCharacteristicSlices.actual_original_zero_tangent_rank_nullity
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.G
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.ns
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.ss
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.vv
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.zz
#print axioms CannasHarness.KernelHamiltonianRaw.SignCalibration.true_negative_radial_value

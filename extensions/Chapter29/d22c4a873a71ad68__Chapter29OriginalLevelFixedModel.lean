import CannasHarness.Chapter29KernelLevelCharacteristic

/-! One fixed finite-dimensional model for ALL original zero-level
points. Its dimension and each kernel equivalence are derived from
the actual native surjective differential, not supplied by a witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelLevelCharacteristic
open CannasHarness.Chapter29ActualKernelMomentRegularValue
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

def actualKernelLevelModelDimension : ℕ :=
  Module.finrank ℝ (s→ℂ)-Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal s).ker

/-- A single actual finite real coordinate space, independent of z. -/
abbrev ActualKernelLevelModel := Fin (actualKernelLevelModelDimension Gamma normal s)→ℝ

theorem actual_kernel_tangent_fixed_finrank_of_surjective (z : s→ℂ)
    (hSurj : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal s z).ker=
      actualKernelLevelModelDimension Gamma normal s :=
  Nat.eq_sub_of_add_eq (actual_moment_kernel_finrank_of_surjective Gamma normal s z hSurj)

/-- Generic actual-rank helper; original entries derive hSurj rather
than requesting a regularity witness. -/
def actualKernelTangentFixedCoordinates (z : s→ℂ)
    (hSurj : Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    (actualKernelMomentDifferential Gamma normal s z).ker≃L[ℝ]ActualKernelLevelModel Gamma normal s := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  exact (LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]
    exact actual_kernel_tangent_fixed_finrank_of_surjective Gamma normal s z hSurj)).toContinuousLinearEquiv

variable [FiniteDimensional ℝ D] {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

include h0 hCompact hPrim hCharts in
theorem actual_original_kernel_tangent_fixed_finrank (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal S.indices z).ker=
      actualKernelLevelModelDimension Gamma normal S.indices := by
  apply actual_kernel_tangent_fixed_finrank_of_surjective
  rw [← actualKernelMoment_fderiv]
  exact actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz

/-- Constructed continuous-linear coordinates on the actual derivative
kernel at EVERY original zero point, with the SAME fixed target. -/
def actualOriginalKernelTangentCoordinates (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    (actualKernelMomentDifferential Gamma normal S.indices z).ker≃L[ℝ]
      ActualKernelLevelModel Gamma normal S.indices := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  exact (LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]
    exact actual_original_kernel_tangent_fixed_finrank Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)).toContinuousLinearEquiv

end CannasHarness.Chapter29OriginalLevelFixedModel

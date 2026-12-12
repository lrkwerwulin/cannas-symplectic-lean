import CannasHarness.Chapter29NativeKernelMomentDerivative
import CannasHarness.Chapter29ActiveRealNormalKernel
import Mathlib.LinearAlgebra.Complex.Module

/-! Actual native Frechet surjectivity of literal nu at EVERY zero-level
point, from the constructed complete active integral basis extension.
Regularity is a conclusion, not a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActiveRealNormalKernel
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

/-- Same literal differential with its output converted to algebraic
dual only for native finite-dimensional transpose linear algebra. -/
def actualKernelMomentAlgebraicDifferential (z : s→ℂ) :
    (s→ℂ)→ₗ[ℝ]Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker :=
  (LinearMap.toContinuousLinearMap.symm :
    ((actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ)≃ₗ[ℝ]
      Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker).toLinearMap.comp
      (actualKernelMomentDifferential Gamma normal s z).toLinearMap

/-- Native differential annihilation forces v_i=0 at each nonzero
complex coordinate, by testing w with the single entry z_i. -/
theorem actual_transpose_zero_inactive_coordinates (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (hv : ∀w : s→ℂ,actualKernelMomentDifferential Gamma normal s z w v=0)
    (i : s) (hzi : z i≠0) : v.val i=0 := by
  classical
  have h := hv (Pi.single i (z i))
  rw [actualKernelMomentDifferential_value] at h
  have hSum : (∑k : s,v.val k*((z k).re*((Pi.single i (z i) : s→ℂ) k).re+
      (z k).im*((Pi.single i (z i) : s→ℂ) k).im))=v.val i*Complex.normSq (z i) := by
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same,Complex.normSq_apply]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hn
      exact False.elim (hn (Finset.mem_univ i))
  rw [hSum] at h
  have hm : v.val i*Complex.normSq (z i)=0 := by linarith
  have hn : Complex.normSq (z i)≠0 := fun he ↦ hzi (Complex.normSq_eq_zero.mp he)
  exact (mul_eq_zero.mp hm).resolve_right hn

variable [FiniteDimensional ℝ D] {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ)) (q : D→L[ℝ]ℝ)
  (A : ActualActiveNormalsBasisExtension (J := Fin n) Gamma normal bounds P s q)

omit [FiniteDimensional ℝ D] in
include h0 A in
/-- Actual onto differential, derived from real active-support kernel
triviality and the native finite-dimensional bilinear transpose theorem. -/
theorem actual_differential_surjective_of_constructed_active_extension
    (z : s→ℂ)
    (hq : ∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val)) :
    Function.Surjective (actualKernelMomentDifferential Gamma normal s z) := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  have hTrans : Function.Injective (actualKernelMomentAlgebraicDifferential Gamma normal s z).flip := by
    intro a b he
    have hDiff (w : s→ℂ) : actualKernelMomentDifferential Gamma normal s z w (a-b)=0 := by
      have h := congrArg (fun f : Module.Dual ℝ (s→ℂ) ↦ f w) he
      change actualKernelMomentDifferential Gamma normal s z w a=
        actualKernelMomentDifferential Gamma normal s z w b at h
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hAway (i : s) (hi : q (normal i.val).val≠bounds i.val) : (a-b).val i=0 := by
      have hzi : z i≠0 := fun hz ↦ hi ((actual_zero_coordinate_iff_active Gamma normal bounds s z q hq i).mp hz)
      exact actual_transpose_zero_inactive_coordinates Gamma normal s z (a-b) hDiff i hzi
    have hab := actual_active_supported_real_kernel_trivial Gamma Z0 R0 h0 normal bounds P s q A (a-b) hAway
    exact sub_eq_zero.mp hab
  have hOnto : Function.Surjective (actualKernelMomentAlgebraicDifferential Gamma normal s z) :=
    (LinearMap.flip_injective_iff₁ (B := actualKernelMomentAlgebraicDifferential Gamma normal s z)).mp hTrans
  intro f
  obtain ⟨w,hw⟩ := hOnto f.toLinearMap
  refine ⟨w,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun g : Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker ↦ g v) hw

variable (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

include h0 hCompact hPrim hCharts in
/-- Native Frechet surjectivity at EVERY original literal zero-level
point. Feasible q and its complete active basis extension are both
constructed, with no regular-value/surjective-derivative hypothesis. -/
theorem actual_original_zero_level_fderiv_surjective (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S.indices) z) := by
  obtain ⟨q,hqP,hq⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds S.indices P S.carrier z).mp hz
  let A := actualActiveNormalsBasisExtension Gamma normal bounds P S hCompact q hqP hPrim hCharts
  rw [actualKernelMoment_fderiv]
  exact actual_differential_surjective_of_constructed_active_extension Gamma normal S.indices
    Z0 R0 h0 bounds P q A z hq

include h0 hCompact hPrim hCharts in
/-- Same actual regularity in the canonical normed target's zero fiber,
using the proved exact equality with literal algebraic nu. -/
theorem actual_continuous_zero_level_fderiv_surjective (z : S.indices→ℂ)
    (hz : actualContinuousKernelMoment Gamma normal bounds S.indices z=0) :
    Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S.indices) z) :=
  actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z
    ((actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices z).mp hz)

include h0 hCompact hCharts in
/-- Raw finite-H regularity: selection and every needed active basis
extension are internally constructed. Nonzero primitive originals,
full period normalization and actual vertex cones remain explicit. -/
theorem actual_raw_finite_halfspace_zero_regular [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀z : S0.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S0.indices z=0→
      Function.Surjective (fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds S0.indices) z) := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
  dsimp only
  intro z hz
  obtain ⟨q,hqP,hq⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds S0.indices P S0.carrier z).mp hz
  obtain ⟨A⟩ := exists_raw_finite_halfspace_active_basis_extension Gamma normal bounds P
    hCompact q hqP hCharts hP hPrimitive
  rw [actualKernelMoment_fderiv]
  exact actual_differential_surjective_of_constructed_active_extension Gamma normal S0.indices
    Z0 R0 h0 bounds P q A z hq

end CannasHarness.Chapter29ActualKernelMomentRegularValue

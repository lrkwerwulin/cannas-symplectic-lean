import CannasHarness.Chapter29NativeKernelMomentDerivative
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness of the actual ORIGINAL affine kernel-moment zero set
from compactness of its finite-H carrier. This is distinct from native
regularity or the still-unconstructed level manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualKernelZeroCompact
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

omit [FiniteDimensional ℝ D] in
theorem actual_original_kernel_zero_isClosed :
    IsClosed {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
  have h : IsClosed {z : s→ℂ | actualContinuousKernelMoment Gamma normal bounds s z=0} :=
    isClosed_eq (actualKernelMoment_contDiff Gamma normal bounds s).continuous continuous_const
  have he : {z : s→ℂ | actualContinuousKernelMoment Gamma normal bounds s z=0}=
      {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
    ext z
    exact actualContinuousKernelMoment_zero_iff Gamma normal bounds s z
  exact he ▸ h

/-- True compact zero set, not a supplied closed or bounded level.
All per-coordinate bounds are constructed by maxima on the same P. -/
theorem actual_original_kernel_zero_isCompact (P : Set (D→L[ℝ]ℝ)) (hCompact : IsCompact P)
    (hP : P=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma normal) bounds s) :
    IsCompact {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0} := by
  classical
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  letI : ProperSpace ℂ := FiniteDimensional.proper ℝ ℂ
  by_cases hne : P.Nonempty
  · have hMax (i : s) : ∃x∈P,∀q∈P,
        2*(bounds i.val-q (normal i.val).val)≤2*(bounds i.val-x (normal i.val).val) := by
      obtain ⟨x,hx,hm⟩ := hCompact.exists_isMaxOn hne
        (show ContinuousOn (fun q : D→L[ℝ]ℝ ↦ 2*(bounds i.val-q (normal i.val).val)) P from
          (by fun_prop : Continuous (fun q : D→L[ℝ]ℝ ↦ 2*(bounds i.val-q (normal i.val).val))).continuousOn)
      exact ⟨x,hx,fun q hq ↦ hm hq⟩
    choose x hx hMax using hMax
    let radius : s→ℝ := fun i ↦ Real.sqrt (2*(bounds i.val-x i (normal i.val).val))
    have hBox : IsCompact {z : s→ℂ | ∀i, z i∈Metric.closedBall 0 (radius i)} :=
      isCompact_pi_infinite (fun i ↦ isCompact_closedBall (0 : ℂ) (radius i))
    apply hBox.of_isClosed_subset (actual_original_kernel_zero_isClosed Gamma normal bounds s)
    intro z hz i
    obtain ⟨q,hq,hEq⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds s P hP z).mp hz
    have hxLe : x i (normal i.val).val≤bounds i.val := by
      have h := hx i
      rw [hP] at h
      exact h i.val i.property
    have hNonneg : 0≤2*(bounds i.val-x i (normal i.val).val) := by linarith
    have hB := hMax i q hq
    have hs := Real.sq_sqrt hNonneg
    have hNs := Complex.normSq_eq_norm_sq (z i)
    have hn : ‖z i‖≤radius i := by
      dsimp [radius]
      nlinarith [hEq i,Real.sqrt_nonneg (2*(bounds i.val-x i (normal i.val).val)),norm_nonneg (z i)]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hn
  · have he : {z : s→ℂ | actualRestrictedKernelMoment Gamma normal bounds s z=0}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨q,hq,_⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds s P hP z).mp hz
      exact hne ⟨q,hq⟩
    rw [he]
    exact isCompact_empty

end CannasHarness.Chapter29ActualKernelZeroCompact

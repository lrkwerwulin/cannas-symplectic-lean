import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open Set
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch27SkewPositiveDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An invertible real skew-adjoint operator has positive determinant.
Only the diagonal of the skew identity is needed. -/
theorem det_pos_of_inner_eq_zero (S : E →L[ℝ] E)
    (hS : ∀ x, inner ℝ (S x) x = 0) (hd : S.det ≠ 0) : 0 < S.det := by
  let L : ℝ → E →L[ℝ] E := fun t ↦ (1-t) • ContinuousLinearMap.id ℝ E + t • S
  have hl0 : L 0 = ContinuousLinearMap.id ℝ E := by simp [L]
  have hl1 : L 1 = S := by simp [L]
  have hc : Continuous fun t ↦ (L t).det :=
    ContinuousLinearMap.continuous_det.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).det ≠ 0 := by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · intro hzero
      have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot).mp hzero
      apply hker
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hx' : (1-t) • x + t • S x = 0 := by simpa [L] using hx
      have hv : (1-t) * inner ℝ x x = 0 := by
        simpa only [inner_add_left, real_inner_smul_left, hS, mul_zero, add_zero, inner_zero_left]
          using congrArg (fun y : E ↦ inner ℝ y x) hx'
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hlt.ne.symm))
    · simpa only [hl1] using hd
  by_contra! hn
  have h0 : (0 : ℝ) ∈ Icc ((L 1).det) ((L 0).det) := by
    constructor
    · simpa only [hl1] using hn
    · rw [hl0]
      change (0:ℝ) ≤ (LinearMap.id : E →ₗ[ℝ] E).det
      simp
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn h0
  exact hne t ht hz

end CannasHarness.Smooth.Ch27SkewPositiveDet

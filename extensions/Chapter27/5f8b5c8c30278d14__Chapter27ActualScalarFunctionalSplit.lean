import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Equiv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch27ActualRegularChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual splitting by the original nonzero real covector. The genuine
kernel subtype has its inherited norm and scalar structure. No metric,
splitting/endowed kernel basis or equivalence is supplied. -/
theorem exists_actual_scalar_functional_split (D : E →L[ℝ] ℝ) (hD : D ≠ 0) :
    ∃ L : E ≃L[ℝ] ℝ × LinearMap.ker D.toLinearMap,
      ∀ u : E, (L u).1 = D u := by
  have hex : ∃ v : E, D v ≠ 0 := by
    by_contra! h
    exact hD (ContinuousLinearMap.ext fun v => (h v).trans (zero_apply v).symm)
  obtain ⟨v,hv⟩ := hex
  let e : E := (D v)⁻¹ • v
  have he : D e = 1 := by
    change D ((D v)⁻¹ • v) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  let K := LinearMap.ker D.toLinearMap
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - D.smulRight e
  have hQ (u : E) : Q u ∈ K := by
    change D (u-D u • e) = 0
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
  let QK := Q.codRestrict K hQ
  let A : E →L[ℝ] ℝ × K := D.prod QK
  let B : ℝ × K →L[ℝ] E :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight e).comp (ContinuousLinearMap.fst ℝ ℝ K) +
      K.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ K)
  have hA (u : E) : (A u).1 = D u := rfl
  have hB (u : ℝ × K) : B u = u.1 • e + (u.2 : E) := rfl
  have hBA : LeftInverse B A := by
    intro u
    change D u • e + (u-D u • e) = u
    abel
  have hAB : RightInverse B A := by
    rintro ⟨t,k⟩
    have hk : D k.1 = 0 := k.2
    have hDk : D (t • e + (k : E)) = t := by rw [map_add,map_smul,he,hk,smul_eq_mul,mul_one,add_zero]
    apply Prod.ext
    · rw [hA,hB]
      exact hDk
    · apply Subtype.ext
      change (B (t,k))-D (B (t,k)) • e = (k : E)
      rw [hB,hDk]
      abel
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B hBA hAB,hA⟩

#print axioms exists_actual_scalar_functional_split
end CannasHarness.Smooth.Ch27ActualRegularChart

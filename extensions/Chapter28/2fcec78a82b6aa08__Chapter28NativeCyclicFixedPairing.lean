import CannasHarness.Chapter28NativeCyclicFixedProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology ContinuousLinearMap
open scoped BigOperators
namespace CannasHarness.Chapter28NativeCyclicFixedPairing

open CannasHarness.Chapter28NativeCyclicFixedProjection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Literal two-slot pullback of a continuous real bilinear pairing. -/
def cyclicBilinearPullback (ω : F →L[ℝ] F →L[ℝ] ℝ) (J : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ E F ℝ).flip J).comp ω).comp J

theorem cyclicBilinearPullback_apply (ω : F →L[ℝ] F →L[ℝ] ℝ) (J : E →L[ℝ] F) (u v : E) :
    cyclicBilinearPullback ω J u v = ω (J u) (J v) := rfl

variable (A : E →L[ℝ] E) (m : ℕ) (hm : 0<m) (hA : A^m = 1)
variable (ω : E →L[ℝ] E →L[ℝ] ℝ) (hPres : ∀ u v, ω (A u) (A v) = ω u v)
local notation "K" => nativeCyclicFixedSubspace A
local notation "P" => nativeCyclicFixedProjection A m hA

include hm hPres

/-- Finite averaging in the second slot does not change its original
pairing against an actual fixed vector. No chosen orthogonal model. -/
theorem nativeCyclicFixed_pairing_projection (u : K) (v : E) :
    ω (u:E) (P v : E) = ω (u:E) v := by
  have hU : A (u:E) = u := (mem_nativeCyclicFixedSubspace A u).mp u.property
  have hpow (j : ℕ) : ω (u:E) ((A^j) v) = ω (u:E) v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp]
      have h := hPres (u:E) ((A^j) v)
      rw [hU] at h
      exact h.trans ih
  have hb : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  change ω (u:E) (nativeCyclicFixedAverage A m v) = ω (u:E) v
  simp only [nativeCyclicFixedAverage,smul_apply,sum_apply,
    map_smul,map_sum,hpow,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hb,one_smul]

variable (hND : ∀ u, (∀ v, ω u v = 0) → u = 0)
include hND

include hA in
/-- The actual fixed-space restriction has zero left radical, using
the genuine ambient pairing and its actual Reynolds projection. -/
theorem nativeCyclicFixed_restriction_nondegenerate (u : K)
    (hu : ∀ v : K, ω (u:E) (v:E) = 0) : u=0 := by
  apply Subtype.ext
  change (u:E)=0
  apply hND
  intro v
  exact (nativeCyclicFixed_pairing_projection A m hm hA ω hPres u v).symm.trans (hu (P v))

/-- For an alternating ambient pairing (in skew form), its literal
fixed-space symplectic annihilator is the kernel of the actual average. -/
theorem nativeCyclicFixed_projection_kernel_iff (hSkew : ∀ u v, ω u v = - ω v u) (v : E) :
    P v = 0 ↔ ∀ u : K, ω v (u:E) = 0 := by
  constructor
  · intro h u
    have h₁ := nativeCyclicFixed_pairing_projection A m hm hA ω hPres u v
    rw [h] at h₁
    rw [hSkew v (u:E),←h₁]
    simp
  · intro h
    apply nativeCyclicFixed_restriction_nondegenerate A m hm hA ω hPres hND (P v)
    intro u
    rw [hSkew (P v : E) (u:E),nativeCyclicFixed_pairing_projection A m hm hA ω hPres,
      hSkew (u:E) v,h u,neg_zero,neg_zero]

#print axioms cyclicBilinearPullback_apply
#print axioms nativeCyclicFixed_pairing_projection
#print axioms nativeCyclicFixed_restriction_nondegenerate
#print axioms nativeCyclicFixed_projection_kernel_iff
end CannasHarness.Chapter28NativeCyclicFixedPairing

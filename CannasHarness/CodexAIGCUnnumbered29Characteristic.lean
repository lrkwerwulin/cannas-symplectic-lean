import CannasHarness.CodexAIGCUnnumbered29ActualLevelRegularity
import CannasHarness.CodexAIGCUnnumbered29TorusTangent
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
noncomputable section
namespace CannasHarness.Delzant
open CannasHarness.Smooth
variable {n d : ℕ}

/-- The existing ambient alternating tensor, viewed as a bilinear map. -/
def ch29AmbientBilin (d : ℕ) : LinearMap.BilinForm ℝ (Fin d → ℂ) :=
  ∑ i : Fin d, (
    (Complex.reCLM.comp (ContinuousLinearMap.proj i)).toLinearMap.smulRight
      (Complex.imCLM.comp (ContinuousLinearMap.proj i)).toLinearMap -
    (Complex.imCLM.comp (ContinuousLinearMap.proj i)).toLinearMap.smulRight
      (Complex.reCLM.comp (ContinuousLinearMap.proj i)).toLinearMap)

theorem ch29AmbientBilin_apply (u w : Fin d → ℂ) :
    ch29AmbientBilin d u w = delzantCoordinateStdForm (Fin d) ![u,w] := by
  rw [delzantCoordinateStdForm_apply]
  simp [ch29AmbientBilin, Finset.sum_sub_distrib, smul_eq_mul]

/-- Unit-radian phase velocities in the actual diagonal action. -/
def ch29InfinitesimalPhase (z : Fin d → ℂ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) where
  toFun α i := α i • (Complex.I * z i)
  map_add' α β := by ext i; exact add_smul _ _ _
  map_smul' r α := by ext i; exact mul_smul _ _ _

private theorem ch29AmbientBilin_nondegenerate : (ch29AmbientBilin d).Nondegenerate := by
  have hleft : (ch29AmbientBilin d).SeparatingLeft := by
    intro u hu
    have h := hu (fun i ↦ Complex.I * u i)
    rw [ch29AmbientBilin_apply, delzantCoordinateStdForm_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    have hs (i : Fin d) : 0 ≤ (u i).re * (u i).re - (u i).im * -(u i).im := by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hs i)).mp h
    ext i
    have := hz i (Finset.mem_univ _)
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]
  refine ⟨hleft, ?_⟩
  intro w hw
  apply hleft w
  intro u
  have h := hw u
  rw [ch29AmbientBilin_apply, delzantCoordinateStdForm_apply] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  rw [← neg_zero, ← h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


private theorem ch29Phase_pair (bounds : Fin d → ℝ) (z u : Fin d → ℂ) (α : Fin d → ℝ) :
    (2 * Real.pi) * ch29AmbientBilin d u (ch29InfinitesimalPhase z α) =
      -(∑ i : Fin d, α i * fderiv ℝ (ambientMoment bounds) z u i) := by
  rw [ch29AmbientBilin_apply, delzantCoordinateStdForm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [ch29InfinitesimalPhase, Complex.mul_re, Complex.mul_im,
    ch29AmbientMoment_fderiv_apply]
  ring

private theorem ch29Angle_pair_momentPlane (v : Fin d → Fin n → ℤ)
    (α : (ch28RealProjection v).ker) (a : Fin d → ℝ) (ha : a ∈ ch29MomentPlane v) :
    ∑ i : Fin d, α.val i * a i = 0 := by
  obtain ⟨x,rfl⟩ := ha
  simp only [ContinuousLinearMap.coe_coe, ch29DualProjectionCLM_apply]
  apply ch29KernelAngle_pair_dualProjection
  intro j
  have H : ch28RealProjection v α.val = 0 := α.property
  have h := congrFun H j
  change (∑ i : Fin d, α.val i • fun k : Fin n ↦ (v i k : ℝ)) j = 0 at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h

private theorem ch29Phase_kernel_injective (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (z : Fin d → ℂ) (hD : Function.Surjective (fderiv ℝ (ch29Constraint v bounds) z)) :
    Function.Injective ((ch29InfinitesimalPhase z).domRestrict (ch28RealProjection v).ker) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro α hα
  apply Subtype.ext
  funext i
  let a : Fin d → ℝ := Pi.single i 1
  obtain ⟨u, hu⟩ := hD ((ch29MomentPlane v).mkQ a)
  rw [ch29Constraint_fderiv_apply] at hu
  have ht : a - fderiv ℝ (ambientMoment bounds) z u ∈ ch29MomentPlane v := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (ch29MomentPlane v).mkQ (_ - _) = 0
    rw [map_sub, hu, sub_self]
  have hp := ch29Phase_pair bounds z u α.val
  change ch29InfinitesimalPhase z α.val = 0 at hα
  rw [hα, map_zero, mul_zero, zero_eq_neg] at hp
  have hq := ch29Angle_pair_momentPlane v α _ ht
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hp, sub_zero] at hq
  simpa [a, Pi.single_apply, mul_ite] using hq

/-- At the literal Delzant zero level, the right symplectic orthogonal of the
constraint derivative kernel equals the image of the actual kernel Lie plane
under the infinitesimal diagonal phase map. No zero-level manifold is assumed. -/
theorem ch29Constraint_orthogonal_eq_infinitesimalPhase
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) :
    (ch29AmbientBilin d).orthogonal (fderiv ℝ (ch29Constraint v bounds) z).ker =
      LinearMap.range ((ch29InfinitesimalPhase z).domRestrict (ch28RealProjection v).ker) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨α,rfl⟩ u hu
    have h := LinearMap.mem_ker.mp hu
    change fderiv ℝ (ch29Constraint v bounds) z u = 0 at h
    rw [ch29Constraint_fderiv_apply] at h
    have hp := ch29Angle_pair_momentPlane v α _ ((Submodule.Quotient.mk_eq_zero _).mp h)
    have he := ch29Phase_pair bounds z u α.val
    rw [hp, neg_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · rw [LinearMap.BilinForm.finrank_orthogonal ch29AmbientBilin_nondegenerate,
      ch29Constraint_finrank_ker_on_zeroLevel v bounds hD hF z hz]
    rw [← (LinearEquiv.ofInjective _ (ch29Phase_kernel_injective v bounds z
      (ch29Constraint_fderiv_surjective_on_zeroLevel v bounds hD hF z hz))).finrank_eq]
    have h := LinearMap.finrank_range_add_finrank_ker (ch28RealProjection v)
    rw [LinearMap.range_eq_top.mpr (ch28Projection_surjective_of_delzant v bounds hD hF).2,
      finrank_top] at h
    simp [Module.finrank_pi_fintype] at h ⊢
    omega

/-- The pointwise radical of the standard form on the regular constraint
tangent kernel is exactly the infinitesimal reducing directions. -/
theorem ch29Constraint_radical_eq_infinitesimalPhase
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) :
    (fderiv ℝ (ch29Constraint v bounds) z).ker ⊓
      (ch29AmbientBilin d).orthogonal (fderiv ℝ (ch29Constraint v bounds) z).ker =
      LinearMap.range ((ch29InfinitesimalPhase z).domRestrict (ch28RealProjection v).ker) := by
  rw [ch29Constraint_orthogonal_eq_infinitesimalPhase v bounds hD hF z hz, inf_eq_right]
  rintro _ ⟨α,rfl⟩
  apply LinearMap.mem_ker.mpr
  change fderiv ℝ (ch29Constraint v bounds) z (ch29InfinitesimalPhase z α.val) = 0
  rw [ch29Constraint_fderiv_apply]
  have he : fderiv ℝ (ambientMoment bounds) z (ch29InfinitesimalPhase z α.val) = 0 := by
    funext i
    rw [ch29AmbientMoment_fderiv_apply]
    simp [ch29InfinitesimalPhase, Complex.mul_re, Complex.mul_im]
    ring
  rw [he, map_zero]

/-- These angle directions exponentiate into the literal kernel subgroup.
With period-one torus coordinates the actual orbit derivative is 2π times
the radian-normalized phase direction. -/
theorem ch29KernelPhase_actual_curve
    (v : Fin d → Fin n → ℤ) (z : Fin d → ℂ) (α : (ch28RealProjection v).ker) :
    (∀ t : ℝ, torusProjection v (ch28TorusLift (t • α.val)) = 1) ∧
      HasDerivAt (fun t : ℝ ↦ diagonalAction (ch28TorusLift (t • α.val)) z)
        ((2 * Real.pi) • ch29InfinitesimalPhase z α.val) 0 := by
  constructor
  · intro t
    have ha : ch28RealProjection v α.val = 0 := α.property
    rw [ch28TorusProjection_lift, map_smul, ha, smul_zero]
    funext j
    simp [ch28TorusLift]
  · apply hasDerivAt_pi.mpr
    intro i
    have h := (ch29TorusLift_complex_hasDerivAt α.val i).mul_const (z i)
    refine h.congr_deriv ?_
    simp [ch29InfinitesimalPhase, Pi.smul_apply, Complex.real_smul]
    ring

#print axioms ch29AmbientBilin_apply
#print axioms ch29Constraint_orthogonal_eq_infinitesimalPhase
#print axioms ch29Constraint_radical_eq_infinitesimalPhase
#print axioms ch29KernelPhase_actual_curve

end CannasHarness.Delzant

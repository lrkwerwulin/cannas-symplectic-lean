import CannasHarness.CodexAIGCChapter24WeightedCircleEllipsoid
import CannasHarness.CodexAIGCChapter24WeightedCircleEllipsoidManifold
import CannasHarness.CodexAIGCChapter23SmoothLevelAction
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Native intrinsic comparison for Cannas da Silva §24.5, p.150/PDF158:b005.
The domain inherits the actual project's regular-fiber atlas. The target
has Mathlib's independent stereographic sphere atlas. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24WeightedCircle
open Ch23MomentImage

abbrev SphereAmbient := WithLp 2 (ℂ × ℂ)
abbrev UnitSphere3 := Metric.sphere (0 : SphereAmbient) 1

local instance : Fact (Module.finrank ℝ SphereAmbient = 3 + 1) :=
  ⟨by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod, Complex.finrank_real_complex]⟩

private def normalize (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    (ℂ × ℂ) ≃L[ℝ] SphereAmbient :=
  let r := Real.sqrt (-2 * ξ)
  let hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  let u : ℝˣ := Units.mk0 (1 / r) (ne_of_gt (one_div_pos.mpr hr))
  ((ellipsoidRescaling k hk).trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm).trans
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := SphereAmbient) u)

private theorem normalize_level (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) (z : ℂ × ℂ) :
    moment k z = ξ ↔ normalize k hk ξ hξ z ∈ UnitSphere3 := by
  let w : SphereAmbient := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm
    (ellipsoidRescaling k hk z)
  have hw : ‖w‖ ^ 2 = -2 * moment k z := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact ellipsoidRescaling_radiusSq k hk z
  let r := Real.sqrt (-2 * ξ)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = -2 * ξ := Real.sq_sqrt (by linarith)
  rw [Metric.mem_sphere, dist_zero_right]
  change moment k z = ξ ↔ ‖(1 / r) • w‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
  rw [one_div_mul_eq_div, div_eq_iff hr.ne', one_mul]
  constructor
  · intro h
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [hw,h,hr2]
  · intro h
    rw [h,hr2] at hw
    linarith

private theorem isRegular (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    ∀ p : NegativeLevel k ξ,
      Function.Surjective (mfderiv 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) (moment k) p.val) :=
  fun p => moment_negative_regular k hk ξ hξ p.val p.property

/-- Intrinsic smooth comparison of two independently constructed atlases. -/
def negativeLevelSphereDiffeomorph (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI := regularFiberChartedSpace (E := ℂ × ℂ) (moment k) ξ
      (moment_contMDiff k) (isRegular k hk ξ hξ)
    NegativeLevel k ξ ≃ₘ⟮𝓘(ℝ,EllipsoidModel), 𝓡 3⟯ UnitSphere3 := by
  let d := normalize k hk ξ hξ
  have hd (z : ℂ × ℂ) := normalize_level k hk ξ hξ z
  letI := regularFiberChartedSpace (E := ℂ × ℂ) (moment k) ξ
    (moment_contMDiff k) (isRegular k hk ξ hξ)
  letI := regularFiberIsManifold (E := ℂ × ℂ) (moment k) ξ
    (moment_contMDiff k) (isRegular k hk ξ hξ)
  let e : NegativeLevel k ξ ≃ₜ UnitSphere3 := d.toHomeomorph.subtype hd
  refine { toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · have hinc := regularFiberInclusion_contMDiff (E := ℂ × ℂ) (moment k) ξ
      (moment_contMDiff k) (isRegular k hk ξ hξ)
    exact (d.toDiffeomorph.contMDiff.comp hinc).codRestrict_sphere (fun z => (hd z.val).mp z.property)
  · apply regularFiber_contMDiff_of_val (E := ℂ × ℂ) (moment k) ξ
      (moment_contMDiff k) (isRegular k hk ξ hξ)
    exact d.symm.toDiffeomorph.contMDiff.comp (contMDiff_coe_sphere :
      ContMDiff (𝓡 3) 𝓘(ℝ,SphereAmbient) ∞ ((↑) : UnitSphere3 → SphereAmbient))

#print axioms negativeLevelSphereDiffeomorph
end CannasHarness.Smooth.Ch24WeightedCircle

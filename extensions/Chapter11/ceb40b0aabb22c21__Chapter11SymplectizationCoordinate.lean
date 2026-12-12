import CannasHarness.Chapter10GrayNativeAtlasRepair
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The actual symplectization coordinate jet
Cannas Proposition11.2, print64/PDF72:b008. Direct differentiation of
exp(t) times the pulled-back covector gives the exact two-form; its
nondegeneracy follows from the original contact kernel condition.
No Darboux chart, Reeb field, or symplectization provider is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SymplectizationCoordinate
open Ch10GrayNativeContactCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def covectorFst : Dual E →L[ℝ] Dual (E × ℝ) :=
  (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)

def expCovector (a : E → Dual E) (z : E × ℝ) : Dual (E × ℝ) :=
  Real.exp z.2 • covectorFst (a z.1)

theorem expCovector_apply (a : E → Dual E) (z u : E × ℝ) :
    expCovector a z u = Real.exp z.2 * a z.1 u.1 := rfl

theorem expCovector_contDiffOn {a : E → Dual E} {U : Set E}
    (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (expCovector a) (U ×ˢ univ) := by
  have he : ContDiffOn ℝ ∞ (fun z : E × ℝ => Real.exp z.2) (U ×ˢ univ) :=
    (Real.contDiff_exp.comp contDiff_snd).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun z : E × ℝ => covectorFst (a z.1)) (U ×ˢ univ) :=
    covectorFst.contDiff.comp_contDiffOn
      (ha.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  exact he.smul hA

/-- Exact scalar derivative of the native covector coefficient. -/
theorem expCovector_fderiv_eval (a : E → Dual E) (z : E × ℝ)
    (ha : DifferentiableAt ℝ a z.1) (u v : E × ℝ) :
    (fderiv ℝ (expCovector a) z) u v =
      Real.exp z.2 * (u.2 * a z.1 v.1 + (fderiv ℝ a z.1) u.1 v.1) := by
  have hA := covectorFst.hasFDerivAt.comp z (ha.hasFDerivAt.comp z hasFDerivAt_fst)
  have he := (Real.hasDerivAt_exp z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have hb := he.smul hA
  have h := congrArg (fun D : (E × ℝ) →L[ℝ] Dual (E × ℝ) => D u v) hb.fderiv
  change (fderiv ℝ (expCovector a) z) u v = _ at h
  rw [h]
  change Real.exp z.2 * (fderiv ℝ a z.1) u.1 v.1 +
    (u.2 * Real.exp z.2) * a z.1 v.1 = _
  ring

/-- d(exp(t)a)=exp(t)(da+dt∧a), with the actual differentiated
covector and the literal signs of the printed primitive. -/
theorem expCovector_dCoordinate (a : E → Dual E) (z : E × ℝ)
    (ha : DifferentiableAt ℝ a z.1) (u v : E × ℝ) :
    dCoordinate (expCovector a) z u v = Real.exp z.2 *
      (dCoordinate a z.1 u.1 v.1 + u.2 * a z.1 v.1 - v.2 * a z.1 u.1) := by
  change (fderiv ℝ (expCovector a) z) u v - (fderiv ℝ (expCovector a) z) v u = _
  rw [expCovector_fderiv_eval a z ha u v,expCovector_fderiv_eval a z ha v u]
  change _ = Real.exp z.2 *
    ((fderiv ℝ a z.1) u.1 v.1 - (fderiv ℝ a z.1) v.1 u.1 + _ - _)
  ring

/-- The original contact kernel condition is exactly enough for the
product two-form to have zero radical, in every finite or infinite model. -/
theorem expCovector_nondegenerate (a : E → Dual E) (z : E × ℝ)
    (ha : DifferentiableAt ℝ a z.1) (ha0 : a z.1 ≠ 0)
    (hker : ∀ u : E, a z.1 u = 0 →
      (∀ v : E, a z.1 v = 0 → dCoordinate a z.1 u v = 0) → u = 0) :
    ∀ u : E × ℝ, (∀ v : E × ℝ, dCoordinate (expCovector a) z u v = 0) → u = 0 := by
  intro u hu
  have hExp : Real.exp z.2 ≠ 0 := Real.exp_ne_zero _
  have hVertical := hu (0,1)
  rw [expCovector_dCoordinate a z ha] at hVertical
  have hU : a z.1 u.1 = 0 := by
    have hv : -(Real.exp z.2 * a z.1 u.1) = 0 := by
      simpa only [map_zero,zero_apply,mul_zero,one_mul,add_zero,zero_sub,mul_neg] using hVertical
    exact (mul_eq_zero.mp (neg_eq_zero.mp hv)).resolve_left hExp
  have hX : u.1 = 0 := hker u.1 hU (by
    intro v hv
    have h := hu (v,0)
    rw [expCovector_dCoordinate a z ha] at h
    have hh : Real.exp z.2 * dCoordinate a z.1 u.1 v = 0 := by
      simpa only [hv,mul_zero,zero_mul,add_zero,sub_zero] using h
    exact (mul_eq_zero.mp hh).resolve_left hExp)
  obtain ⟨v,hv⟩ : ∃ v : E, a z.1 v ≠ 0 := by
    by_contra! hn
    exact ha0 (ContinuousLinearMap.ext hn)
  have h := hu (v,0)
  rw [expCovector_dCoordinate a z ha,hX] at h
  have hh : Real.exp z.2 * (u.2 * a z.1 v) = 0 := by
    simpa only [map_zero,zero_apply,zero_mul,zero_add,sub_zero] using h
  have ht : u.2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hExp)).resolve_right hv
  exact Prod.ext hX ht

end CannasHarness.Smooth.Ch11SymplectizationCoordinate

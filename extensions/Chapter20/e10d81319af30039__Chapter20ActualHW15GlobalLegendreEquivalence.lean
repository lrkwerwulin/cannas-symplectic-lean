import CannasHarness.Chapter20ActualHW15QuadraticAttainment
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Global invertibility for the native Legendre derivative, not an assumed inverse. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

/-- Strict positivity of the real directional Hessian forces equality of
gradient covectors only at equal original points. -/
theorem hw15_actual_legendre_injective {F : V → ℝ} (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    Function.Injective (fderiv ℝ F) := by
  intro p q hpq
  by_contra hne
  let v := q - p
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let a := fun t : ℝ => p + t • v
  let ψ := fun t : ℝ => fderiv ℝ F (a t) v
  have hn : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    norm_num
    exact WithTop.coe_le_coe.mpr le_top
  have hD : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right hn).differentiable one_ne_zero
  have hd (t : ℝ) : HasDerivAt ψ ((fderiv ℝ (fderiv ℝ F) (a t) v) v) t := by
    have ha : HasDerivAt a v t := by
      simpa only [a,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
    have hg := (hD (a t)).hasFDerivAt.comp_hasDerivAt t ha
    simpa only [ψ,Function.comp_apply,map_zero,add_zero] using hg.clm_apply
      (hasDerivAt_const t v)
  have hm : StrictMono ψ := strictMono_of_deriv_pos (fun t => by rw [(hd t).deriv]; exact hpos _ _ hv)
  have h0 : a 0 = p := by simp [a]
  have h1 : a 1 = q := by simp only [a,one_smul,v]; abel
  have ht : ψ 0 < ψ 1 := hm zero_lt_one
  change fderiv ℝ F (a 0) v < fderiv ℝ F (a 1) v at ht
  rw [h0,h1,hpq] at ht
  exact (lt_irrefl _ ht)

variable [FiniteDimensional ℝ V]

/-- The Hessian derivative of the map (p\mapsto dF_p), as an actual
continuous linear equivalence on the original vector space and its full dual. -/
theorem hw15_actual_hessian_derivative_equivalence {F : V → ℝ}
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) (p : V) :
    ∃ H : V ≃L[ℝ] D, (H : V →L[ℝ] D) = fderiv ℝ (fderiv ℝ F) p := by
  let L : V →L[ℝ] D := fderiv ℝ (fderiv ℝ F) p
  have hi : Function.Injective L := by
    intro x y hxy
    by_contra hn
    have hh := hpos p (x - y) (sub_ne_zero.mpr hn)
    change 0 < L (x - y) (x - y) at hh
    have hz : L (x - y) = 0 := (L.map_sub x y).trans (sub_eq_zero.mpr hxy)
    rw [hz] at hh
    simp at hh
  let J : Module.Dual ℝ V ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ D := Module.Finite.of_surjective J.toLinearMap J.surjective
  have hr : Module.finrank ℝ V = Module.finrank ℝ D :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans J.finrank_eq
  let E := LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hi hr
  refine ⟨E.toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.coe_injective rfl

theorem hw15_actual_global_legendre_smooth_equivalence {F : V → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (hG : HW15BookQuadraticGrowth F) :
    ∃ e : V ≃ₜ D, (∀ p, e p = fderiv ℝ F p) ∧ ContDiff ℝ ∞ e.symm := by
  let g := fderiv ℝ F
  have hg : ContDiff ℝ ∞ g := hF.fderiv_right (by simp)
  have hi : Function.Injective g := hw15_actual_legendre_injective hF hpos
  have hs : Function.Surjective g := hw15_legendre_global_surjective_of_quadratic
    (hF.differentiable (by simp)) hG
  let e : V ≃ D := Equiv.ofBijective g ⟨hi, hs⟩
  have hleft (p : V) : e.symm (g p) = p := e.symm_apply_apply p
  have hright (ℓ : D) : g (e.symm ℓ) = ℓ := e.apply_symm_apply ℓ
  have hS : ContDiff ℝ ∞ (e.symm : D → V) := by
    apply contDiff_iff_contDiffAt.mpr
    intro ℓ
    let p := e.symm ℓ
    obtain ⟨H,hH⟩ := hw15_actual_hessian_derivative_equivalence hpos p
    have hd : HasFDerivAt g (H : V →L[ℝ] D) p := by
      rw [hH]
      exact (hg.differentiable (by simp) p).hasFDerivAt
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hga : ContDiffAt ℝ ∞ g p := hg.contDiffAt
    have heq := (hga.hasStrictFDerivAt' hd hn).localInverse_unique
      (Filter.Eventually.of_forall hleft)
    have hS := (hga.to_localInverse hd hn).congr_of_eventuallyEq heq
    rwa [hright ℓ] at hS
  exact ⟨{toEquiv := e, continuous_toFun := hg.continuous, continuous_invFun := hS.continuous},
    fun _ => rfl, hS⟩

#print axioms hw15_actual_legendre_injective
#print axioms hw15_actual_hessian_derivative_equivalence
#print axioms hw15_actual_global_legendre_smooth_equivalence
end CannasHarness.Legendre.Ch20

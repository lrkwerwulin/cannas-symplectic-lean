import CannasHarness.Chapter19ActualMixedIsometricGeodesic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Literal mixed-model coefficient and curve consumers, with calibration
on a true nonlinear coordinate map. The correction is nonzero for exp at 0. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 460000
noncomputable section

open Set Filter Function
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch19MixedChristoffel

namespace CannasHarness.Audit.Ch19MixedChristoffel

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} {g : E → Gram E} {k : F → Gram F}
    {f : E → F} {r : F → E}

theorem raw_metric_inverse_derivative_and_coefficient (h : CoordinateIsometry U V g k f r)
    {x : E} (hx : x ∈ U) (u v : E) :
    (fderiv ℝ r (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E ∧
    fderiv ℝ f x (christoffel g x u v) =
      christoffel k (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
      fderiv ℝ (fderiv ℝ f) x u v :=
  ⟨(h.fderiv_inverse hx).1,h.christoffel_change hx u v⟩

theorem raw_true_geodesic_ode_iff (h : CoordinateIsometry U V g k f r)
    (W : Set ℝ) (hw : IsOpen W) (γ : ℝ → E)
    (hm : MapsTo γ W U) (hγ : ContDiffOn ℝ 2 γ W) :
    (∀ t ∈ W, deriv (deriv γ) t + christoffel g (γ t) (deriv γ t) (deriv γ t) = 0) ↔
    ∀ t ∈ W, deriv (deriv (f ∘ γ)) t +
      christoffel k (f (γ t)) (deriv (f ∘ γ) t) (deriv (f ∘ γ) t) = 0 :=
  (h.actual_geodesic_iff hw hm hγ).2

end General

private def flatGram : ℝ → Gram ℝ := fun _ => ContinuousLinearMap.mul ℝ ℝ
private def expGram : ℝ → Gram ℝ := fun x => (Real.exp x * Real.exp x) • flatGram x
private def positiveLine : Set ℝ := Ioi 0

private theorem flatMetric : ChartMetric positiveLine flatGram where
  open_domain := isOpen_Ioi
  smooth := contDiffOn_const
  symmetric := fun _ _ u v => mul_comm u v
  positive := fun _ _ _ hv => mul_self_pos.mpr hv

private theorem expMetric : ChartMetric (univ : Set ℝ) expGram where
  open_domain := isOpen_univ
  smooth := by
    let L : ℝ →L[ℝ] Gram ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (flatGram 0)
    have hL : ContDiff ℝ 1 (L : ℝ → Gram ℝ) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := Gram ℝ) (n := 1) L
    have he : ContDiff ℝ 1 (fun x : ℝ => Real.exp x * Real.exp x) :=
      Real.contDiff_exp.mul Real.contDiff_exp
    change ContDiffOn ℝ 1 (fun x : ℝ => L (Real.exp x * Real.exp x)) univ
    exact (hL.comp he).contDiffOn
  symmetric := by
    intro x _ u v
    change Real.exp x * Real.exp x * (u*v) = Real.exp x * Real.exp x * (v*u)
    rw [mul_comm u v]
  positive := by
    intro x _ v hv
    exact mul_pos (mul_pos (Real.exp_pos x) (Real.exp_pos x)) (mul_self_pos.mpr hv)

private theorem frechet_exp_apply (x v : ℝ) :
    fderiv ℝ Real.exp x v = v * Real.exp x := by
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
  rfl

private theorem expCoordinate :
    CoordinateIsometry (univ : Set ℝ) positiveLine expGram flatGram Real.exp Real.log where
  source_metric := expMetric
  target_metric := flatMetric
  smooth := Real.contDiff_exp.contDiffOn
  smooth_inv := fun _ hx => (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt
  forward := fun x _ => Real.exp_pos x
  backward := mapsTo_univ _ _
  left_inv := fun x _ => Real.log_exp x
  right_inv := fun _ hy => Real.exp_log hy
  preserves := by
    intro x _ u v
    rw [frechet_exp_apply,frechet_exp_apply]
    change Real.exp x * Real.exp x * (u*v) = (u*Real.exp x) * (v*Real.exp x)
    ring

private theorem constant_gram_christoffel_zero (x u v : ℝ) :
    christoffel flatGram x u v = 0 := by
  have hD : fderiv ℝ flatGram x = 0 := by
    change fderiv ℝ (fun _ : ℝ => ContinuousLinearMap.mul ℝ ℝ) x = 0
    simp
  have hz : koszulCovector flatGram x u v = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    rw [koszulCovector_apply, hD]
    simp
  unfold christoffel
  rw [hz,map_zero]

theorem raw_nonlinear_correction_nonzero : christoffel expGram 0 1 1 = 1 := by
  have hacc := coordinate_path_acceleration (f := Real.exp) (γ := id)
    (U := (univ : Set ℝ)) (W := (univ : Set ℝ)) isOpen_univ isOpen_univ
    (mapsTo_univ _ _) Real.contDiff_exp.contDiffOn contDiff_id.contDiffOn (mem_univ (0:ℝ))
  have hB : fderiv ℝ (fderiv ℝ Real.exp) 0 1 1 = 1 := by
    simpa only [Function.comp_id,deriv_id',Real.deriv_exp,Real.exp_zero,id_eq,
      deriv_const,map_zero,add_zero] using hacc.symm
  have hs := expCoordinate.christoffel_change (x := (0:ℝ)) (mem_univ _) 1 1
  simpa only [frechet_exp_apply,Real.exp_zero,mul_one,constant_gram_christoffel_zero,
    zero_add,hB] using hs

theorem raw_actual_log_curve_geodesic :
    ∀ t ∈ positiveLine, deriv (deriv Real.log) t +
      christoffel expGram (Real.log t) (deriv Real.log t) (deriv Real.log t) = 0 := by
  have he {t : ℝ} (ht : t ∈ positiveLine) : (Real.exp ∘ Real.log) =ᶠ[𝓝 t] id :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) (fun _ hy => Real.exp_log hy)
  have hd {t : ℝ} (ht : t ∈ positiveLine) : deriv (Real.exp ∘ Real.log) t = 1 :=
    (he ht).deriv_eq.trans (deriv_id t)
  have htgt : ∀ t ∈ positiveLine, CannasHarness.Smooth.Ch19MixedChristoffel.residual flatGram (Real.exp ∘ Real.log) t = 0 := by
    intro t ht
    have he' : deriv (Real.exp ∘ Real.log) =ᶠ[𝓝 t] (fun _ => 1) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) (fun _ hy => hd hy)
    unfold CannasHarness.Smooth.Ch19MixedChristoffel.residual
    simp only [he'.deriv_eq,deriv_const,constant_gram_christoffel_zero,add_zero]
  exact (expCoordinate.actual_geodesic_iff isOpen_Ioi (mapsTo_univ _ _)
    expCoordinate.smooth_inv).2.mpr htgt

#print axioms raw_metric_inverse_derivative_and_coefficient
#print axioms raw_true_geodesic_ode_iff
#print axioms raw_nonlinear_correction_nonzero
#print axioms raw_actual_log_curve_geodesic

end CannasHarness.Audit.Ch19MixedChristoffel

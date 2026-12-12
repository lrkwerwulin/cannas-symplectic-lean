import CannasHarness.Chapter11ViterboActualSmoothPeriodicInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Viterbo's actual smooth periodic inverse is symmetric for the real
interval integral pairing, via the exact boundary cancellation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicSymmetry
open Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboSmoothOperator (J : E→L[ℝ]E) (k : ℝ) (x : ℝ→E) (t : ℝ) : E :=
  -J (deriv x t)+k•x t

/-- A norm-preserving real complex structure is automatically skew for the
actual inner product, proved by polarization without choosing coordinates. -/
theorem actual_viterbo_complex_structure_skew (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖) (u v : E) :
    ⟪J u,v⟫=-⟪u,J v⟫ := by
  have hinner (a b : E) : ⟪J a,J b⟫=⟪a,b⟫ := by
    have hsq := congrArg (fun z : ℝ=>z^2) (hJiso (a+b))
    change ‖J (a+b)‖^2=‖a+b‖^2 at hsq
    rw [map_add,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq] at hsq
    simp only [inner_add_left,inner_add_right] at hsq
    rw [real_inner_comm (J b) (J a),real_inner_comm b a,
      real_inner_self_eq_norm_sq (J a),real_inner_self_eq_norm_sq (J b),
      hJiso a,hJiso b,real_inner_self_eq_norm_sq a,real_inner_self_eq_norm_sq b] at hsq
    linarith only [hsq,real_inner_comm (J b) (J a),real_inner_comm b a]
  have he := hinner u (J v)
  rw [hJ,inner_neg_right] at he
  linarith

theorem actual_viterbo_operator_boundary_pairing (J : E→L[ℝ]E)
    (hskew : ∀ u v,⟪J u,v⟫=-⟪u,J v⟫) (k a b : ℝ)
    (x y : ℝ→E) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    (∫ t in a..b,⟪actualViterboSmoothOperator J k x t,y t⟫) -
      (∫ t in a..b,⟪x t,actualViterboSmoothOperator J k y t⟫) =
      ⟪x b,J (y b)⟫-⟪x a,J (y a)⟫ := by
  let U : ℝ→ℝ := fun t=>⟪actualViterboSmoothOperator J k x t,y t⟫
  let V : ℝ→ℝ := fun t=>⟪x t,actualViterboSmoothOperator J k y t⟫
  have hoper {f : ℝ→E} (hf : ContDiff ℝ ∞ f) :
      Continuous (actualViterboSmoothOperator J k f) :=
    (J.continuous.comp (hf.continuous_deriv (by simp))).neg.add
      (continuous_const.smul hf.continuous)
  have hU : Continuous U := (hoper hx).inner hy.continuous
  have hV : Continuous V := hx.continuous.inner (hoper hy)
  have hderiv (t : ℝ) : HasDerivAt (fun s=>⟪x s,J (y s)⟫) (U t-V t) t := by
    have hxd := (hx.differentiable (by simp) t).hasDerivAt
    have hyd := (hy.differentiable (by simp) t).hasDerivAt
    have hJy : HasDerivAt (fun s=>J (y s)) (J (deriv y t)) t :=
      J.hasFDerivAt.comp_hasDerivAt t hyd
    have heq : U t-V t=⟪x t,J (deriv y t)⟫+⟪deriv x t,J (y t)⟫ := by
      simp only [U,V,actualViterboSmoothOperator,inner_add_left,inner_add_right,
        inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,hskew]
      ring
    rw [heq]
    exact hxd.inner ℝ hJy
  change (∫ t in a..b,U t)-(∫ t in a..b,V t) = _
  rw [←intervalIntegral.integral_sub (hU.intervalIntegrable a b) (hV.intervalIntegrable a b)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hderiv t)
    ((hU.sub hV).intervalIntegrable a b)

theorem actual_viterbo_operator_symmetric_on_period (J : E→L[ℝ]E)
    (hskew : ∀ u v,⟪J u,v⟫=-⟪u,J v⟫) (k T : ℝ)
    (x y : ℝ→E) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxT : x T=x 0) (hyT : y T=y 0) :
    (∫ t in (0:ℝ)..T,⟪actualViterboSmoothOperator J k x t,y t⟫) =
      (∫ t in (0:ℝ)..T,⟪x t,actualViterboSmoothOperator J k y t⟫) := by
  apply sub_eq_zero.mp
  rw [actual_viterbo_operator_boundary_pairing J hskew k 0 T x y hx hy,hxT,hyT,sub_self]

variable [CompleteSpace E]

theorem actual_viterbo_smooth_inverse_symmetric (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖) (k T : ℝ)
    (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0)
    (f g : ℝ→E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfT : Periodic f T) (hgT : Periodic g T) :
    (∫ t in (0:ℝ)..T,⟪actualViterboPeriodicInverse J k T f t,g t⟫) =
      (∫ t in (0:ℝ)..T,⟪f t,actualViterboPeriodicInverse J k T g t⟫) := by
  let x := actualViterboPeriodicInverse J k T f
  let y := actualViterboPeriodicInverse J k T g
  obtain ⟨hx,hxT,hDx⟩ := actual_viterbo_smooth_periodic_inverse_correct J hJ k T hn f hf hfT
  obtain ⟨hy,hyT,hDy⟩ := actual_viterbo_smooth_periodic_inverse_correct J hJ k T hn g hg hgT
  have hxp : x T=x 0 := by simpa only [zero_add] using hxT 0
  have hyp : y T=y 0 := by simpa only [zero_add] using hyT 0
  have hX : actualViterboSmoothOperator J k x=f := funext hDx
  have hY : actualViterboSmoothOperator J k y=g := funext hDy
  have hp := actual_viterbo_operator_symmetric_on_period J
    (actual_viterbo_complex_structure_skew J hJ hJiso) k T x y hx hy hxp hyp
  rw [hX,hY] at hp
  exact hp.symm

#print axioms actual_viterbo_complex_structure_skew
#print axioms actual_viterbo_operator_boundary_pairing
#print axioms actual_viterbo_operator_symmetric_on_period
#print axioms actual_viterbo_smooth_inverse_symmetric
end CannasHarness.Smooth.Ch11ViterboActualPeriodicSymmetry


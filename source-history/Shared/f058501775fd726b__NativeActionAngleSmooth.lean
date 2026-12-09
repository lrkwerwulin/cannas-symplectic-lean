import CannasHarness.NativeActionAngleInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open scoped ContDiff

namespace CannasHarness.NativeDelzant

private theorem momentRadius_contDiffAt {b : ℝ} (hb : 0 < b) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (momentRadius t : ℂ)) b := by
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => t / Real.pi) b :=
    contDiffAt_id.div_const _
  have hs := (Real.contDiffAt_sqrt (n := ∞) (div_pos hb Real.pi_pos).ne').comp b hd
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp b hs

private theorem periodOnePhase_contDiff : ContDiff ℝ ∞ (fun t : ℝ => (periodOnePhase t : ℂ)) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have he : (fun t : ℝ => (periodOnePhase t : ℂ)) =
      (fun t : ℝ => Complex.exp ((((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) := by
    funext t
    simp [periodOnePhase, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  rw [he]
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp h

/-- The realized action-angle map is smooth at each positive radial lift. -/
theorem actionAngleLift_contDiffAt {n : ℕ} {x : RealAngleLift n} (hx : x ∈ positiveLift n) :
    ContDiffAt ℝ ∞ actionAngleLift x := by
  apply contDiffAt_pi.mpr
  intro i
  have hb : ContDiffAt ℝ ∞ (fun y : RealAngleLift n => y.1 i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffAt.comp x
      contDiffAt_fst
  have ha : ContDiffAt ℝ ∞ (fun y : RealAngleLift n => y.2 i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffAt.comp x
      contDiffAt_snd
  exact (periodOnePhase_contDiff.contDiffAt.comp x ha).mul
    ((momentRadius_contDiffAt (hx i)).comp x hb)

theorem actionAngleLift_contDiffOn (n : ℕ) :
    ContDiffOn ℝ ∞ (@actionAngleLift n) (positiveLift n) :=
  fun _ hx => (actionAngleLift_contDiffAt hx).contDiffWithinAt

private theorem smoothOrder_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-- Local chart of the actual lifted action-angle parametrization. -/
def actionAngleOpenPartialHomeomorph {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) : OpenPartialHomeomorph (RealAngleLift n) (Fin n → ℂ) :=
  (actionAngleLift_contDiffAt hx).toOpenPartialHomeomorph actionAngleLift
    (actionAngleLift_hasFDerivAt_equiv hx) smoothOrder_ne_zero

theorem actionAngleOpenPartialHomeomorph_coe {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) :
    (actionAngleOpenPartialHomeomorph hx : RealAngleLift n → (Fin n → ℂ)) = actionAngleLift :=
  rfl

theorem actionAngleOpenPartialHomeomorph_source {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) : x ∈ (actionAngleOpenPartialHomeomorph hx).source :=
  (actionAngleLift_contDiffAt hx).mem_toOpenPartialHomeomorph_source
    (actionAngleLift_hasFDerivAt_equiv hx) smoothOrder_ne_zero

theorem actionAngleOpenPartialHomeomorph_target {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) :
    actionAngleLift x ∈ (actionAngleOpenPartialHomeomorph hx).target :=
  (actionAngleLift_contDiffAt hx).image_mem_toOpenPartialHomeomorph_target
    (actionAngleLift_hasFDerivAt_equiv hx) smoothOrder_ne_zero

theorem actionAngleLocalInverse_contDiffAt {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) :
    ContDiffAt ℝ ∞ (actionAngleOpenPartialHomeomorph hx).symm (actionAngleLift x) :=
  (actionAngleLift_contDiffAt hx).to_localInverse
    (actionAngleLift_hasFDerivAt_equiv hx) smoothOrder_ne_zero

theorem actionAngleLocalInverse_hasStrictFDerivAt {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) :
    HasStrictFDerivAt (actionAngleOpenPartialHomeomorph hx).symm
      ((actionAngleDifferentialEquiv hx).symm : (Fin n → ℂ) →L[ℝ] RealAngleLift n)
      (actionAngleLift x) :=
  ((actionAngleLift_contDiffAt hx).hasStrictFDerivAt'
    (actionAngleLift_hasFDerivAt_equiv hx) smoothOrder_ne_zero).to_localInverse

theorem actionAngleLocalInverse_fderiv {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (v : Fin n → ℂ) :
    fderiv ℝ (actionAngleOpenPartialHomeomorph hx).symm (actionAngleLift x) v =
      inverseActionAngleFDeriv x v := by
  rw [(actionAngleLocalInverse_hasStrictFDerivAt hx).hasFDerivAt.fderiv]
  exact actionAngleDifferentialEquiv_symm_apply hx v

end CannasHarness.NativeDelzant

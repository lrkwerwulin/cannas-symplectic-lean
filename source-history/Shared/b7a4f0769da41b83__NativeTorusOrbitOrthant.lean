import CannasHarness.NativeCoordinateRotation
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped NNReal

namespace CannasHarness.NativeDelzant

theorem standardMoment_nonnegative {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    0 ≤ standardMoment z i := mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg _)

def standardMomentOrthant {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ≥0 :=
  fun i => ⟨standardMoment z i, standardMoment_nonnegative z i⟩

theorem continuous_standardMomentOrthant (n : ℕ) :
    Continuous (standardMomentOrthant : (Fin n → ℂ) → (Fin n → ℝ≥0)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact continuous_const.mul (Complex.continuous_normSq.comp (continuous_apply i))

/-- A continuous section through the positive real axes, also defined
at every boundary face of the orthant. -/
def positiveRealSection {n : ℕ} (b : Fin n → ℝ≥0) : Fin n → ℂ :=
  fun i => (Real.sqrt ((b i : ℝ) / Real.pi) : ℂ)

theorem continuous_positiveRealSection (n : ℕ) :
    Continuous (positiveRealSection : (Fin n → ℝ≥0) → (Fin n → ℂ)) := by
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_subtype_val.comp (continuous_apply i)).div_const Real.pi))

theorem standardMoment_section {n : ℕ} (b : Fin n → ℝ≥0) :
    standardMomentOrthant (positiveRealSection b) = b := by
  funext i
  apply Subtype.ext
  change Real.pi * Complex.normSq (↑(Real.sqrt (↑(b i) / Real.pi))) = ↑(b i)
  have hs : (Real.sqrt ((b i : ℝ) / Real.pi)) ^ 2 = (b i : ℝ) / Real.pi :=
    Real.sq_sqrt (div_nonneg (b i).property Real.pi_pos.le)
  calc
    _ = Real.pi * (Real.sqrt ((b i : ℝ) / Real.pi)) ^ 2 := by rw [Complex.normSq_ofReal, sq]
    _ = Real.pi * ((b i : ℝ) / Real.pi) := congrArg (Real.pi * ·) hs
    _ = _ := by field_simp [Real.pi_ne_zero]

private theorem coordinate_phase_exists (z w : ℂ) (h : Complex.normSq z = Complex.normSq w) :
    ∃ q : AddCircle (1 : ℝ), (AddCircle.toCircle q : ℂ) * z = w := by
  have hn : ‖z‖ = ‖w‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg w)).mp h
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (hn.symm.trans (by simp [hz]))
    exact ⟨0, by simp [hz, hw]⟩
  · let c : Circle := ⟨w / z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr hz)])⟩
    refine ⟨unitAddCirclePhase.symm c, ?_⟩
    have hc : AddCircle.toCircle (unitAddCirclePhase.symm c) = c := by
      simpa only [unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using
        unitAddCirclePhase.apply_symm_apply c
    rw [hc]
    exact div_mul_cancel₀ w hz

theorem standardMoment_eq_iff_orbit {n : ℕ} (z w : Fin n → ℂ) :
    standardMomentOrthant z = standardMomentOrthant w ↔
      ∃ q : NativeTorus n, coordinateRotation q z = w := by
  constructor
  · intro h
    have hs (i : Fin n) : Complex.normSq (z i) = Complex.normSq (w i) := by
      have hi := congrArg (fun f : Fin n → ℝ≥0 => (f i : ℝ)) h
      change Real.pi * Complex.normSq (z i) = Real.pi * Complex.normSq (w i) at hi
      exact mul_left_cancel₀ Real.pi_ne_zero hi
    choose q hq using fun i => coordinate_phase_exists (z i) (w i) (hs i)
    exact ⟨q, funext hq⟩
  · rintro ⟨q, rfl⟩
    funext i
    exact Subtype.ext (congrFun (standardMoment_invariant q z).symm i)

/-- The setoid is the original orbit relation by the exact fiber theorem. -/
def standardTorusOrbitSetoid (n : ℕ) : Setoid (Fin n → ℂ) :=
  Setoid.ker standardMomentOrthant

theorem standardTorusOrbitSetoid_rel {n : ℕ} (z w : Fin n → ℂ) :
    (standardTorusOrbitSetoid n).r z w ↔ ∃ q : NativeTorus n, coordinateRotation q z = w :=
  standardMoment_eq_iff_orbit z w

/-- The actual topological orbit quotient of complex n-space is the full closed
orthant; the continuous inverse sends b to the class of its real section. -/
def standardTorusOrbitHomeomorph (n : ℕ) :
    Quotient (standardTorusOrbitSetoid n) ≃ₜ (Fin n → ℝ≥0) where
  toFun := Quotient.lift standardMomentOrthant (fun _ _ h => h)
  invFun b := Quotient.mk (standardTorusOrbitSetoid n) (positiveRealSection b)
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro z
    apply Quotient.sound
    exact standardMoment_section (standardMomentOrthant z)
  right_inv := standardMoment_section
  continuous_toFun :=
    (continuous_standardMomentOrthant n).quotient_lift (fun _ _ h => h)
  continuous_invFun := (@continuous_quotient_mk' _ _ (standardTorusOrbitSetoid n)).comp (continuous_positiveRealSection n)

@[simp] theorem standardTorusOrbitHomeomorph_mk {n : ℕ} (z : Fin n → ℂ) :
    standardTorusOrbitHomeomorph n (Quotient.mk (standardTorusOrbitSetoid n) z) = standardMomentOrthant z := rfl

end CannasHarness.NativeDelzant

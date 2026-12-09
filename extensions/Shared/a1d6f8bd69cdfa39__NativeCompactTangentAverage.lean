import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace CannasHarness.NativeDelzant

section Average
variable {G E V : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def averagedInner (μ : Measure G) (ρ : G →* (E →L[ℝ] E))
    (Q : E →L[ℝ] V) (x y : E) : ℝ :=
  ∫ g, ⟪Q (ρ g x), Q (ρ g y)⟫ ∂μ

variable (μ : Measure G) (ρ : G →* (E →L[ℝ] E))
  (Q : E →L[ℝ] V)

omit [TopologicalSpace G] [BorelSpace G] [CompactSpace G] in
theorem averagedInner_symm (x y : E) : averagedInner μ ρ Q x y = averagedInner μ ρ Q y x := by
  unfold averagedInner
  congr 1
  funext g
  exact real_inner_comm _ _

private theorem averagedInner_integrand_integrable [IsFiniteMeasure μ] (hρ : Continuous ρ)
    (x y : E) : Integrable (fun g => ⟪Q (ρ g x), Q (ρ g y)⟫) μ := by
  have hc (v : E) : Continuous (fun g : G => Q (ρ g v)) :=
    Q.continuous.comp ((ContinuousLinearMap.apply ℝ E v).continuous.comp hρ)
  exact (hc x |>.inner (hc y)).integrable_of_hasCompactSupport
    isClosed_closure.isCompact

theorem averagedInner_add_left [IsFiniteMeasure μ] (hρ : Continuous ρ) (x y z : E) :
    averagedInner μ ρ Q (x+y) z = averagedInner μ ρ Q x z + averagedInner μ ρ Q y z := by
  unfold averagedInner
  simp only [map_add, inner_add_left]
  exact integral_add (averagedInner_integrand_integrable μ ρ Q hρ x z)
    (averagedInner_integrand_integrable μ ρ Q hρ y z)

omit [TopologicalSpace G] [BorelSpace G] [CompactSpace G] in
theorem averagedInner_smul_left (a : ℝ) (x y : E) :
    averagedInner μ ρ Q (a • x) y = a * averagedInner μ ρ Q x y := by
  unfold averagedInner
  simp only [map_smul, real_inner_smul_left]
  exact integral_const_mul a _

theorem averagedInner_pos [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hρ : Continuous ρ)
    (hQ : Function.Injective Q) {x : E} (hx : x ≠ 0) : 0 < averagedInner μ ρ Q x x := by
  have hp (g : G) : 0 < ⟪Q (ρ g x), Q (ρ g x)⟫ := by
    apply real_inner_self_pos.mpr
    intro hz
    have hzero : ρ g x = 0 := hQ (hz.trans (map_zero Q).symm)
    have hback : ρ g⁻¹ (ρ g x) = x := by
      change (ρ g⁻¹ * ρ g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hzero, map_zero] at hback
    exact hx hback.symm
  unfold averagedInner
  apply (integral_pos_iff_support_of_nonneg (fun g => (hp g).le)
    (averagedInner_integrand_integrable μ ρ Q hρ x x)).2
  have hs : Function.support (fun g => ⟪Q (ρ g x), Q (ρ g x)⟫) = Set.univ := by
    ext g
    exact iff_true_intro (hp g).ne'
  rw [hs]
  exact pos_iff_ne_zero.mpr (fun h => hμ (measure_univ_eq_zero.mp h))

omit [TopologicalSpace G] [BorelSpace G] [CompactSpace G] in
theorem averagedInner_invariant [MeasurableMul G] [IsMulRightInvariant μ] (t : G) (x y : E) :
    averagedInner μ ρ Q (ρ t x) (ρ t y) = averagedInner μ ρ Q x y := by
  unfold averagedInner
  let f : G → ℝ := fun g => ⟪Q (ρ g x), Q (ρ g y)⟫
  have he := (measurableEmbedding_mulRight t).integral_map (μ := μ) f
  rw [map_mul_right_eq_self μ t] at he
  calc
    _ = ∫ g, f (g * t) ∂μ := by
      congr 1
      funext g
      simp only [f, map_mul]
      rfl
    _ = _ := he.symm

/-- Averaging produces a symmetric bilinear form; positivity and invariance are
certified by the preceding theorems for this very form. -/
def averagedInnerForm [IsFiniteMeasure μ] (hρ : Continuous ρ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (averagedInner μ ρ Q)
    (averagedInner_add_left μ ρ Q hρ)
    (averagedInner_smul_left μ ρ Q)
    (fun x y z => by rw [averagedInner_symm μ ρ Q x (y+z),
      averagedInner_add_left μ ρ Q hρ, averagedInner_symm μ ρ Q y x,
      averagedInner_symm μ ρ Q z x])
    (fun _ x y => by rw [averagedInner_symm μ ρ Q x, averagedInner_smul_left μ ρ Q,
      averagedInner_symm μ ρ Q y x]; rfl)

theorem averagedInnerForm_apply [IsFiniteMeasure μ] (hρ : Continuous ρ) (x y : E) :
    averagedInnerForm μ ρ Q hρ x y = averagedInner μ ρ Q x y := rfl

end Average

end CannasHarness.NativeDelzant

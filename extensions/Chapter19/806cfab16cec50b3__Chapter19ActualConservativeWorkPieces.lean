import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The true work integral along the actual within-interval velocity.
Smooth paths can be cut or parametrized afresh, with the given
orientation and no joint assumed to be smooth by fiat. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff RealInnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19ConservativePotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualPathWork (F : E → E) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ⟪F (γ t), derivWithin γ (Icc a b) t⟫

def SmoothPathIndependent (F : E → E) : Prop :=
  ∀ (γ η : ℝ → E) (a b c d : ℝ), a < b → c < d →
    ContDiffOn ℝ ∞ γ (Icc a b) → ContDiffOn ℝ ∞ η (Icc c d) →
    γ a = η c → γ b = η d → actualPathWork F γ a b = actualPathWork F η c d

def segmentWork (F : E → E) (x v : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪F (x + t • v), v⟫

def referenceWork (F : E → E) (p q : E) : ℝ :=
  actualPathWork F (fun t : ℝ => p + t • (q - p)) 0 1

theorem actual_path_work_congr {F : E → E} {γ η : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (h : EqOn γ η (Icc a b)) :
    actualPathWork F γ a b = actualPathWork F η a b := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  change ⟪F (γ t), derivWithin γ (Icc a b) t⟫ = ⟪F (η t), derivWithin η (Icc a b) t⟫
  rw [h ht', derivWithin_congr h (h ht')]

theorem actual_path_work_eq_full_deriv {F : E → E} {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : Differentiable ℝ γ) :
    actualPathWork F γ a b = ∫ t in a..b, ⟪F (γ t), deriv γ t⟫ := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
  change ⟪F (γ t), derivWithin γ (Icc a b) t⟫ = ⟪F (γ t), deriv γ t⟫
  rw [(hγ t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht')]

theorem actual_path_work_split {F : E → E} (hF : Continuous F)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    actualPathWork F γ a c = actualPathWork F γ a b + actualPathWork F γ b c := by
  have hi : Continuous (fun t : ℝ => ⟪F (γ t), deriv γ t⟫) :=
    (hF.comp hγ.continuous).inner hγ.continuous_deriv_one
  rw [actual_path_work_eq_full_deriv (hab.trans hbc) hγ.differentiable_one,
      actual_path_work_eq_full_deriv hab hγ.differentiable_one,
      actual_path_work_eq_full_deriv hbc hγ.differentiable_one]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a b)
    (hi.intervalIntegrable b c)).symm

theorem actual_segment_integrand_continuous {F : E → E} (hF : Continuous F) (x v : E) :
    Continuous (fun t : ℝ => ⟪F (x + t • v),v⟫) :=
  (hF.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const

theorem actual_work_reparametrized_segment {F : E → E} (hF : Continuous F)
    (x v : E) {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ)
    {a b : ℝ} (hab : a < b) (ha : τ a = 0) (hb : τ b = 1) :
    actualPathWork F (fun t : ℝ => x + τ t • v) a b = segmentWork F x v := by
  let g := fun s : ℝ => ⟪F (x + s • v),v⟫
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => x + τ s • v) (deriv τ t • v) t :=
    (((hτ.differentiable_one t).hasDerivAt).smul_const v).const_add x
  rw [actual_path_work_eq_full_deriv hab (fun t => (hd t).differentiableAt)]
  calc
    (∫ t in a..b, ⟪F (x + τ t • v), deriv (fun s : ℝ => x + τ s • v) t⟫)
        = ∫ t in a..b, (g ∘ τ) t * deriv τ t := by
          apply intervalIntegral.integral_congr
          intro t _
          change ⟪F (x + τ t • v), deriv (fun s : ℝ => x + τ s • v) t⟫ = g (τ t) * deriv τ t
          rw [(hd t).deriv,real_inner_smul_right]
          exact mul_comm _ _
    _ = segmentWork F x v := by
      rw [intervalIntegral.integral_comp_mul_deriv
        (fun t _ => (hτ.differentiable_one t).hasDerivAt)
        hτ.continuous_deriv_one.continuousOn (actual_segment_integrand_continuous hF x v),ha,hb]
      rfl

theorem actual_reference_work_eq_segment {F : E → E} (hF : Continuous F) (p q : E) :
    referenceWork F p q = segmentWork F p (q - p) :=
  actual_work_reparametrized_segment hF p (q - p) contDiff_id zero_lt_one rfl rfl

#print axioms actual_path_work_congr
#print axioms actual_path_work_eq_full_deriv
#print axioms actual_path_work_split
#print axioms actual_work_reparametrized_segment
#print axioms actual_reference_work_eq_segment

end CannasHarness.Smooth.Ch19ConservativePotential

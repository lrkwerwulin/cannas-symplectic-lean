import CannasHarness.Chapter19ActualConservativeWorkPieces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum

/-! An actual globally smooth concatenation with stopped segments.
Path independence is used only for smooth paths, exactly as in the
original mechanical setting. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff RealInnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19ConservativePotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualSmoothJoin (p x h : E) (t : ℝ) : E :=
  p + Real.smoothTransition t • (x - p) + Real.smoothTransition (t - 1) • h

theorem actual_smooth_join_contDiff (p x h : E) : ContDiff ℝ ∞ (actualSmoothJoin p x h) := by
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t - 1)) :=
    hρ.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.add (hρ.smul contDiff_const)).add (hσ.smul contDiff_const)

theorem actual_smooth_join_endpoints (p x h : E) :
    actualSmoothJoin p x h 0 = p ∧ actualSmoothJoin p x h 2 = x + h := by
  have hxp : p + (x - p) = x := by rw [add_comm,sub_add_cancel]
  have h₀ : Real.smoothTransition ((0 : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h₂ : Real.smoothTransition (2 : ℝ) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h₁ : Real.smoothTransition ((2 : ℝ) - 1) = 1 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num,Real.smoothTransition.one]
  constructor
  · simp only [actualSmoothJoin,Real.smoothTransition.zero,h₀,zero_smul,add_zero]
  · simp only [actualSmoothJoin,h₂,h₁,one_smul,hxp]

theorem actual_smooth_join_work {F : E → E} (hF : Continuous F) (p x h : E) :
    actualPathWork F (actualSmoothJoin p x h) 0 2 =
      referenceWork F p x + segmentWork F x h := by
  let ρ := Real.smoothTransition
  let σ := fun t : ℝ => Real.smoothTransition (t - 1)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hσ : ContDiff ℝ ∞ σ := hρ.comp (contDiff_id.sub contDiff_const)
  have hfirst : EqOn (actualSmoothJoin p x h) (fun t : ℝ => p + ρ t • (x - p)) (Icc 0 1) := by
    intro t ht
    simp only [actualSmoothJoin, ρ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.2),
      zero_smul,add_zero]
  have hsecond : EqOn (actualSmoothJoin p x h) (fun t : ℝ => x + σ t • h) (Icc 1 2) := by
    intro t ht
    have hxp : p + (x - p) = x := by rw [add_comm,sub_add_cancel]
    simp only [actualSmoothJoin,σ,Real.smoothTransition.one_of_one_le ht.1,one_smul,hxp]
  have hzσ : σ 1 = 0 := by simp only [σ,sub_self,Real.smoothTransition.zero]
  have hoσ : σ 2 = 1 := by
    simp only [σ,show (2 : ℝ) - 1 = 1 by norm_num,Real.smoothTransition.one]
  rw [actual_path_work_split hF (contDiff_infty.mp (actual_smooth_join_contDiff p x h) 1)
      zero_lt_one (by norm_num : (1:ℝ) < 2),
      actual_path_work_congr zero_le_one hfirst,
      actual_path_work_congr (by norm_num : (1:ℝ) ≤ 2) hsecond,
      actual_work_reparametrized_segment hF p (x - p) (contDiff_infty.mp hρ 1) zero_lt_one
        Real.smoothTransition.zero Real.smoothTransition.one,
      actual_work_reparametrized_segment hF x h (contDiff_infty.mp hσ 1)
        (by norm_num : (1:ℝ) < 2) hzσ hoσ,
      ← actual_reference_work_eq_segment hF p x]

theorem actual_reference_work_increment {F : E → E} (hF : Continuous F)
    (hp : SmoothPathIndependent F) (p x h : E) :
    referenceWork F p (x + h) = referenceWork F p x + segmentWork F x h := by
  unfold referenceWork
  have hs : ContDiff ℝ ∞ (fun t : ℝ => p + t • (x + h - p)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨hzero,htwo⟩ := actual_smooth_join_endpoints p x h
  have he := hp (fun t : ℝ => p + t • (x + h - p)) (actualSmoothJoin p x h) 0 1 0 2 zero_lt_one
    (by norm_num) hs.contDiffOn (actual_smooth_join_contDiff p x h).contDiffOn
    (by simp only [zero_smul,add_zero,hzero])
    (by rw [one_smul,add_comm p _,sub_add_cancel,htwo])
  rw [he]
  exact actual_smooth_join_work hF p x h

#print axioms actual_smooth_join_contDiff
#print axioms actual_smooth_join_endpoints
#print axioms actual_smooth_join_work
#print axioms actual_reference_work_increment

end CannasHarness.Smooth.Ch19ConservativePotential

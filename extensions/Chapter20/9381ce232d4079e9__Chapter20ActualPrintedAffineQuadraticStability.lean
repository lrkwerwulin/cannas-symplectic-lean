import CannasHarness.Chapter20ActualScalarStabilityEquivalences
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The literal second §20.1 scalar family. The proof instantiates the
already accepted general two-tail criterion only at this actual function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace CannasHarness.Smooth.HW15Scalar

def printedAffineQuadratic (a x : ℝ) : ℝ := x^2+a*x

theorem printedAffineQuadratic_contDiff (a : ℝ) : ContDiff ℝ ∞ (printedAffineQuadratic a) :=
  (contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)

theorem printedAffineQuadratic_hasDerivAt (a x : ℝ) :
    HasDerivAt (printedAffineQuadratic a) (2*x+a) x := by
  have h := ((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul a)
  refine h.congr_deriv ?_
  change (2:ℝ)*x^((2:ℕ)-1)*1+a*1 = 2*x+a
  ring

theorem printedAffineQuadratic_fderiv (a x u : ℝ) :
    fderiv ℝ (printedAffineQuadratic a) x u = (2*x+a)*u := by
  rw [(printedAffineQuadratic_hasDerivAt a x).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]

private theorem printedAffineQuadratic_deriv_function (a : ℝ) :
    deriv (printedAffineQuadratic a) = fun x => 2*x+a :=
  funext (fun x => (printedAffineQuadratic_hasDerivAt a x).deriv)

theorem printedAffineQuadratic_second_deriv (a x : ℝ) :
    deriv (deriv (printedAffineQuadratic a)) x = 2 := by
  rw [printedAffineQuadratic_deriv_function]
  exact (((hasDerivAt_id x).const_mul (2:ℝ)).add_const a).congr_deriv (mul_one _) |>.deriv

/-- The actual derivative twice along the book's true affine line. -/
theorem printedAffineQuadratic_directional_second_deriv (a p u t : ℝ) :
    deriv (deriv (fun z => printedAffineQuadratic a (p+z*u))) t = 2*u^2 := by
  let L := fun z : ℝ => p+z*u
  have hL (z : ℝ) : HasDerivAt L u z := by
    have h := (hasDerivAt_const z p).add ((hasDerivAt_id z).mul_const u)
    exact h.congr_deriv (by ring)
  have h1 (z : ℝ) :
      HasDerivAt (fun w => printedAffineQuadratic a (L w)) ((2*L z+a)*u) z :=
    (printedAffineQuadratic_hasDerivAt a (L z)).comp z (hL z)
  have hFun : deriv (fun z => printedAffineQuadratic a (L z)) = fun z => (2*L z+a)*u :=
    funext (fun z => (h1 z).deriv)
  have h2 : HasDerivAt (fun z => (2*L z+a)*u) (2*u^2) t := by
    have hh := ((((hL t).const_mul 2).add_const a).mul_const u)
    exact hh.congr_deriv (by ring)
  change deriv (deriv (fun z => printedAffineQuadratic a (L z))) t = 2*u^2
  rw [hFun]
  exact h2.deriv

theorem printedAffineQuadratic_complete_square (a x : ℝ) :
    printedAffineQuadratic a x = (x+a/2)^2-a^2/4 := by
  unfold printedAffineQuadratic
  ring

theorem printedAffineQuadratic_critical_iff (a x : ℝ) :
    deriv (printedAffineQuadratic a) x = 0 ↔ x = -(a/2) := by
  rw [printedAffineQuadratic_deriv_function]
  constructor <;> intro h <;> linarith only [h]

private theorem printedAffineQuadratic_strict (a x : ℝ) :
    0 < deriv (deriv (printedAffineQuadratic a)) x := by
  rw [printedAffineQuadratic_second_deriv]
  norm_num

private theorem printedAffineQuadratic_diff (a : ℝ) : Differentiable ℝ (printedAffineQuadratic a) :=
  fun x => (printedAffineQuadratic_hasDerivAt a x).differentiableAt

/-- All global minimizers, with their exact original attained value. -/
theorem printedAffineQuadratic_unique_min (a : ℝ) :
    (∀ x : ℝ, IsMinOn (printedAffineQuadratic a) univ x ↔ x = -(a/2)) ∧
    printedAffineQuadratic a (-(a/2)) = -(a^2/4) := by
  have hz := (printedAffineQuadratic_critical_iff a (-(a/2))).2 rfl
  have h := actual_scalar_critical_unique_global_min (printedAffineQuadratic_diff a)
    (printedAffineQuadratic_strict a) hz
  refine ⟨fun x => ⟨h.2 x,?_⟩,?_⟩
  · rintro rfl
    exact h.1
  · rw [printedAffineQuadratic_complete_square]
    ring

theorem printedAffineQuadratic_local_min_iff (a x : ℝ) :
    IsLocalMin (printedAffineQuadratic a) x ↔ x = -(a/2) := by
  constructor
  · intro hx
    exact (printedAffineQuadratic_critical_iff a x).1
      (actual_scalar_local_min_deriv_zero (printedAffineQuadratic_diff a) hx)
  · intro hx
    exact (((printedAffineQuadratic_unique_min a).1 x).2 hx).isLocalMin univ_mem

/-- Both real tails and the book's literal growth at spatial infinity,
using the accepted general scalar implication at this concrete family. -/
theorem printedAffineQuadratic_tendsto_cocompact (a : ℝ) :
    Tendsto (printedAffineQuadratic a) (cocompact ℝ) atTop := by
  have h := actual_scalar_stability_four_iff (printedAffineQuadratic_diff a) (printedAffineQuadratic_strict a)
  have ht := h.2.2.1 ⟨-(a/2),(printedAffineQuadratic_critical_iff a (-(a/2))).2 rfl⟩
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  exact ht

#print axioms printedAffineQuadratic_contDiff
#print axioms printedAffineQuadratic_hasDerivAt
#print axioms printedAffineQuadratic_fderiv
#print axioms printedAffineQuadratic_second_deriv
#print axioms printedAffineQuadratic_directional_second_deriv
#print axioms printedAffineQuadratic_complete_square
#print axioms printedAffineQuadratic_critical_iff
#print axioms printedAffineQuadratic_unique_min
#print axioms printedAffineQuadratic_local_min_iff
#print axioms printedAffineQuadratic_tendsto_cocompact
end CannasHarness.Smooth.HW15Scalar

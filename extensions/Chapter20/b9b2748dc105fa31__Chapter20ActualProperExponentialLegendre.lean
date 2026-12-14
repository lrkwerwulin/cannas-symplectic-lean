import CannasHarness.Chapter20ActualScalarStabilityEquivalences
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! The literal exponential-linear example of Cannas §20.1 under the
§20.2 Legendre definitions. The actual smooth differential has a proper
open stability range; no globally surjective differentiability premise
or quadratic growth is imposed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

def bookExponential (a x : ℝ) : ℝ := Real.exp x + a*x

def bookExponentialPerturbation (a ξ x : ℝ) : ℝ := bookExponential a x - ξ*x

def bookExponentialLegendre (a x : ℝ) : ℝ := fderiv ℝ (bookExponential a) x 1

def bookExponentialStabilityDomain (a : ℝ) : Set ℝ :=
  {ξ | (∀ x : ℝ, 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x) ∧
    Tendsto (bookExponentialPerturbation a ξ) (cocompact ℝ) atTop}

theorem bookExponential_hasDerivAt (a x : ℝ) :
    HasDerivAt (bookExponential a) (Real.exp x + a) x := by
  have h := (Real.hasDerivAt_exp x).add ((hasDerivAt_id x).const_mul a)
  change HasDerivAt (bookExponential a) (Real.exp x + a * 1) x at h
  rwa [mul_one] at h

theorem bookExponential_covector (a x u : ℝ) :
    fderiv ℝ (bookExponential a) x u = (Real.exp x+a)*u := by
  rw [(bookExponential_hasDerivAt a x).hasFDerivAt.fderiv]
  change u*(Real.exp x+a) = (Real.exp x+a)*u
  ring

theorem bookExponentialLegendre_value (a x : ℝ) :
    bookExponentialLegendre a x = Real.exp x + a := by
  simp only [bookExponentialLegendre, bookExponential_covector, mul_one]

theorem bookExponentialPerturbation_eq (a ξ : ℝ) :
    bookExponentialPerturbation a ξ = bookExponential (a-ξ) := by
  funext x
  unfold bookExponentialPerturbation bookExponential
  ring

theorem bookExponentialPerturbation_hasDerivAt (a ξ x : ℝ) :
    HasDerivAt (bookExponentialPerturbation a ξ) (Real.exp x + (a-ξ)) x := by
  rw [bookExponentialPerturbation_eq]
  exact bookExponential_hasDerivAt _ x

theorem bookExponentialPerturbation_second_deriv (a ξ x : ℝ) :
    deriv (deriv (bookExponentialPerturbation a ξ)) x = Real.exp x := by
  have h : deriv (bookExponentialPerturbation a ξ) = fun x => Real.exp x + (a-ξ) :=
    funext (fun y => (bookExponentialPerturbation_hasDerivAt a ξ y).deriv)
  rw [h]
  exact ((Real.hasDerivAt_exp x).add_const (a-ξ)).deriv

theorem bookExponentialPerturbation_critical_iff (a ξ : ℝ) :
    (∃ x, deriv (bookExponentialPerturbation a ξ) x = 0) ↔ a < ξ := by
  constructor
  · rintro ⟨x, hx⟩
    rw [(bookExponentialPerturbation_hasDerivAt a ξ x).deriv] at hx
    linarith [Real.exp_pos x]
  · intro h
    refine ⟨Real.log (ξ-a), ?_⟩
    rw [(bookExponentialPerturbation_hasDerivAt a ξ _).deriv, Real.exp_log (sub_pos.mpr h)]
    ring

theorem bookExponentialStabilityDomain_eq (a : ℝ) :
    bookExponentialStabilityDomain a = Ioi a := by
  ext ξ
  have hdiff : Differentiable ℝ (bookExponentialPerturbation a ξ) :=
    fun x => (bookExponentialPerturbation_hasDerivAt a ξ x).differentiableAt
  have hstrict (x : ℝ) : 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x := by
    rw [bookExponentialPerturbation_second_deriv]
    exact Real.exp_pos x
  have h := (CannasHarness.Smooth.HW15Scalar.actual_scalar_stability_four_iff hdiff hstrict).2.2
  change ((∀ x, 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x) ∧
    Tendsto (bookExponentialPerturbation a ξ) (cocompact ℝ) atTop) ↔ a < ξ
  rw [and_iff_right hstrict, cocompact_eq_atBot_atTop, tendsto_sup, ← h]
  exact bookExponentialPerturbation_critical_iff a ξ

theorem bookExponentialLog_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (fun ξ => Real.log (ξ-a)) (Ioi a) := by
  have h : ContDiffOn ℝ ∞ (fun ξ : ℝ => ξ-a) (Ioi a) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  apply Real.contDiffOn_log.comp h
  intro ξ hξ
  simpa only [mem_compl_iff, mem_singleton_iff] using (sub_pos.mpr hξ).ne'

/-- A genuine open-range Legendre inverse for the actual derivative of
the printed example. The target is not replaced by the whole dual line. -/
def bookExponentialLegendreDiffeomorph (a : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun := bookExponentialLegendre a
  invFun := fun ξ => Real.log (ξ-a)
  source := univ
  target := Ioi a
  map_source' x _ := by
    rw [bookExponentialLegendre_value]
    exact lt_add_of_pos_left a (Real.exp_pos x)
  map_target' _ _ := mem_univ _
  left_inv' x _ := by rw [bookExponentialLegendre_value, add_sub_cancel_right, Real.log_exp]
  right_inv' ξ hξ := by
    rw [bookExponentialLegendre_value, Real.exp_log (sub_pos.mpr hξ), sub_add_cancel]
  open_source := isOpen_univ
  open_target := isOpen_Ioi
  continuousOn_toFun := by
    rw [show bookExponentialLegendre a = (fun x => Real.exp x + a) from
      funext (bookExponentialLegendre_value a)]
    exact (Real.continuous_exp.add continuous_const).continuousOn
  continuousOn_invFun := (bookExponentialLog_smooth a).continuousOn

theorem bookExponentialLegendreDiffeomorph_smooth (a : ℝ) :
    ContDiff ℝ ∞ (bookExponentialLegendreDiffeomorph a) ∧
      ContDiffOn ℝ ∞ (bookExponentialLegendreDiffeomorph a).symm (Ioi a) := by
  refine ⟨?_, bookExponentialLog_smooth a⟩
  change ContDiff ℝ ∞ (bookExponentialLegendre a)
  rw [show bookExponentialLegendre a = (fun x => Real.exp x + a) from
    funext (bookExponentialLegendre_value a)]
  exact Real.contDiff_exp.add contDiff_const

#print axioms bookExponential_covector
#print axioms bookExponentialPerturbation_second_deriv
#print axioms bookExponentialStabilityDomain_eq
#print axioms bookExponentialLegendreDiffeomorph
#print axioms bookExponentialLegendreDiffeomorph_smooth
end CannasHarness.Legendre.Ch20

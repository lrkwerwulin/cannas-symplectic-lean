import CannasHarness.Chapter24WeightedDirectChartCompatibility
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Cannas §25.5: a genuine winding gauge of the trivial radian circle bundle
on the actual two-torus. Its local angular shift is the literal affine lift,
but a global real angle exists exactly at zero winding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

noncomputable section
open Set Topology
namespace CannasHarness.Chapter25ActualTorusWindingGauge
open Chapter24WeightedSupportCircle Chapter24WeightedDirectChartCompatibility

abbrev Base (p : ℝ) := AddCircle p × AddCircle p
abbrev Total (p : ℝ) := AddCircle p × Base p
abbrev CoverBase := ℝ × ℝ
abbrev CoverTotal := ℝ × CoverBase

def baseClass (p : ℝ) (x : CoverBase) : Base p :=
  ((x.1 : AddCircle p),(x.2 : AddCircle p))

def totalClass (p : ℝ) (x : CoverTotal) : Total p :=
  ((x.1 : AddCircle p),baseClass p x.2)

theorem baseClass_continuous (p : ℝ) : Continuous (baseClass p) :=
  ((AddCircle.continuous_mk' p).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' p).comp continuous_snd)

def windingGauge (p : ℝ) (k l : ℤ) (x : Base p) : AddCircle p :=
  k • x.1 + l • x.2

theorem windingGauge_continuous (p : ℝ) (k l : ℤ) : Continuous (windingGauge p k l) :=
  ((continuous_zsmul k).comp continuous_fst).add ((continuous_zsmul l).comp continuous_snd)

def affineAngle (k l : ℤ) (x : CoverBase) : ℝ := (k : ℝ)*x.1+(l : ℝ)*x.2

theorem affineAngle_continuous (k l : ℤ) : Continuous (affineAngle k l) :=
  (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem windingGauge_on_actual_real_coordinates (p : ℝ) (k l : ℤ) (x : CoverBase) :
    (affineAngle k l x : AddCircle p) = windingGauge p k l (baseClass p x) := by
  change ((((k : ℝ)*x.1+(l : ℝ)*x.2) : ℝ) : AddCircle p) =
    k • (x.1 : AddCircle p)+l • (x.2 : AddCircle p)
  rw [← zsmul_eq_mul,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_zsmul]

/-- Native bundle gauge: it is a homeomorphism of the trivial circle bundle
and leaves the actual base point fixed. -/
def windingGaugeHomeomorph (p : ℝ) (k l : ℤ) : Total p ≃ₜ Total p where
  toFun := fun z ↦ (z.1+windingGauge p k l z.2,z.2)
  invFun := fun z ↦ (z.1-windingGauge p k l z.2,z.2)
  left_inv := fun _ ↦ Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv := fun _ ↦ Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := (continuous_fst.add
    ((windingGauge_continuous p k l).comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub
    ((windingGauge_continuous p k l).comp continuous_snd)).prodMk continuous_snd

theorem windingGauge_covers_identity (p : ℝ) (k l : ℤ) (z : Total p) :
    (windingGaugeHomeomorph p k l z).2 = z.2 := rfl

theorem windingGauge_commutes_actual_circle_rotation (p : ℝ) (k l : ℤ)
    (a : AddCircle p) (z : Total p) :
    windingGaugeHomeomorph p k l (a+z.1,z.2) =
      (a+(windingGaugeHomeomorph p k l z).1,(windingGaugeHomeomorph p k l z).2) :=
  Prod.ext (add_assoc _ _ _) rfl

private theorem deck_integer_inducing (p : ℝ) (hp : 0 < p) :
    IsInducing (fun j : ℤ ↦ j • p) := by
  have h := (Homeomorph.mulRight₀ p hp.ne').isInducing.comp Int.isClosedEmbedding_coe_real.isInducing
  convert h using 1
  funext j
  exact zsmul_eq_mul p j

/-- Every continuous real lift on the true covering coordinates differs
from the specified linear angle by one fixed integer deck translate. -/
theorem allCoverAngles_affine (p : ℝ) (hp : 0 < p) (k l : ℤ)
    (F : CoverBase → ℝ) (hF : Continuous F)
    (h : ∀ x, (F x : AddCircle p) = windingGauge p k l (baseClass p x)) :
    ∃ m : ℤ, ∀ x, F x = affineAngle k l x+m • p := by
  have hdeck (x : CoverBase) : ∃ m : ℤ, m • p = F x-affineAngle k l x := by
    apply (AddCircle.coe_eq_zero_iff (p := p)).mp
    rw [AddCircle.coe_sub,h x,windingGauge_on_actual_real_coordinates,sub_self]
  let m : CoverBase → ℤ := fun x ↦ Classical.choose (hdeck x)
  have hm (x : CoverBase) : m x • p = F x-affineAngle k l x := Classical.choose_spec (hdeck x)
  have hmCont : Continuous m := by
    apply (deck_integer_inducing p hp).continuous_iff.mpr
    have he : (fun j : ℤ ↦ j • p) ∘ m = (fun x ↦ F x-affineAngle k l x) := funext hm
    rw [he]
    exact hF.sub (affineAngle_continuous k l)
  refine ⟨m (0,0),fun x ↦ ?_⟩
  have he := TotallyDisconnectedSpace.eq_of_continuous m hmCont x (0,0)
  have hx := hm x
  rw [he] at hx
  linarith only [hx]

theorem allCoverAngles_deck_shifts (p : ℝ) (hp : 0 < p) (k l : ℤ)
    (F : CoverBase → ℝ) (hF : Continuous F)
    (h : ∀ x, (F x : AddCircle p) = windingGauge p k l (baseClass p x)) (x : CoverBase) :
    F (x.1+p,x.2)-F x = (k : ℝ)*p ∧ F (x.1,x.2+p)-F x = (l : ℝ)*p := by
  obtain ⟨m,hm⟩ := allCoverAngles_affine p hp k l F hF h
  constructor
  · rw [hm (x.1+p,x.2),hm x]
    unfold affineAngle
    ring
  · rw [hm (x.1,x.2+p),hm x]
    unfold affineAngle
    ring

theorem global_real_angle_iff_zero_winding (p : ℝ) (hp : 0 < p) (k l : ℤ) :
    (∃ θ : Base p → ℝ, Continuous θ ∧ ∀ x, (θ x : AddCircle p) = windingGauge p k l x) ↔
      k = 0 ∧ l = 0 := by
  constructor
  · rintro ⟨θ,hθ,h⟩
    let F := θ ∘ baseClass p
    have hF : Continuous F := hθ.comp (baseClass_continuous p)
    have hh (x : CoverBase) : (F x : AddCircle p) = windingGauge p k l (baseClass p x) := h _
    have he := allCoverAngles_deck_shifts p hp k l F hF hh (0,0)
    have hx : baseClass p (0+p,0) = baseClass p (0,0) := by
      apply Prod.ext
      · change ((0+p : ℝ) : AddCircle p) = ((0 : ℝ) : AddCircle p)
        rw [zero_add,AddCircle.coe_period,AddCircle.coe_zero]
      · rfl
    have hy : baseClass p (0,0+p) = baseClass p (0,0) := by
      apply Prod.ext
      · rfl
      · change ((0+p : ℝ) : AddCircle p) = ((0 : ℝ) : AddCircle p)
        rw [zero_add,AddCircle.coe_period,AddCircle.coe_zero]
    have hzero1 : (k : ℝ)*p = 0 := by
      have he1 := he.1
      change θ (baseClass p (0+p,0))-θ (baseClass p (0,0)) = _ at he1
      rwa [hx,sub_self,eq_comm] at he1
    have hzero2 : (l : ℝ)*p = 0 := by
      have he2 := he.2
      change θ (baseClass p (0,0+p))-θ (baseClass p (0,0)) = _ at he2
      rwa [hy,sub_self,eq_comm] at he2
    constructor
    · exact_mod_cast ((mul_eq_zero.mp hzero1).resolve_right hp.ne')
    · exact_mod_cast ((mul_eq_zero.mp hzero2).resolve_right hp.ne')
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ ↦ 0,continuous_const,fun x ↦ by simp [windingGauge]⟩

/-- The obstruction is to the usual complex unit-circle expression h=e^{iθ}
for a global real function, not to an artificial covering model. -/
theorem actual_radian_gauge_exp_real_angle_iff (k l : ℤ) :
    (∃ θ : Base (2*Real.pi) → ℝ, Continuous θ ∧ ∀ x,
      Complex.exp ((θ x : ℂ)*Complex.I) = circlePhase (windingGauge (2*Real.pi) k l x)) ↔
      k = 0 ∧ l = 0 := by
  rw [← global_real_angle_iff_zero_winding (2*Real.pi) Real.two_pi_pos k l]
  constructor
  · rintro ⟨θ,hθ,h⟩
    refine ⟨θ,hθ,fun x ↦ ?_⟩
    have he : unitPhase (Multiplicative.ofAdd (θ x : Radian)) =
        unitPhase (Multiplicative.ofAdd (windingGauge (2*Real.pi) k l x)) := by
      apply Units.ext
      change circlePhase (θ x : Radian) = _
      rw [circlePhase_cast]
      exact h x
    exact congrArg Multiplicative.toAdd (unitPhase_injective he)
  · rintro ⟨θ,hθ,h⟩
    exact ⟨θ,hθ,fun x ↦ by rw [← circlePhase_cast,h x]⟩

def inverseLift (k l : ℤ) (x : CoverTotal) : CoverTotal :=
  (x.1-affineAngle k l x.2,x.2)

theorem windingGauge_inverse_on_actual_coordinates (p : ℝ) (k l : ℤ) (x : CoverTotal) :
    (windingGaugeHomeomorph p k l).symm (totalClass p x) = totalClass p (inverseLift k l x) := by
  apply Prod.ext
  · change (x.1 : AddCircle p)-windingGauge p k l (baseClass p x.2) =
      ((x.1-affineAngle k l x.2 : ℝ) : AddCircle p)
    rw [AddCircle.coe_sub,windingGauge_on_actual_real_coordinates]
  · rfl

def fiberCovector : CoverTotal →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ CoverBase
def baseXCovector : CoverTotal →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ CoverBase)
def baseYCovector : CoverTotal →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ CoverBase)

def inverseLiftDerivative (k l : ℤ) : CoverTotal →L[ℝ] CoverTotal :=
  (fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector)).prod
    (ContinuousLinearMap.snd ℝ ℝ CoverBase)

theorem inverseLift_hasFDerivAt (k l : ℤ) (x : CoverTotal) :
    HasFDerivAt (inverseLift k l) (inverseLiftDerivative k l) x := by
  change HasFDerivAt (⇑(inverseLiftDerivative k l)) (inverseLiftDerivative k l) x
  exact (inverseLiftDerivative k l).hasFDerivAt

/-- The genuine inverse gauge in the covering coordinates pulls back the
fiber covector to dt-k dx-l dy, the literal local shift in the book. -/
theorem actual_inverseGauge_fiber_pullback (k l : ℤ) (x : CoverTotal) :
    fiberCovector.comp (fderiv ℝ (inverseLift k l) x) =
      fiberCovector-((k : ℝ) • baseXCovector+(l : ℝ) • baseYCovector) := by
  rw [(inverseLift_hasFDerivAt k l x).fderiv]
  rfl

#print axioms windingGauge_on_actual_real_coordinates
#print axioms windingGaugeHomeomorph
#print axioms windingGauge_commutes_actual_circle_rotation
#print axioms allCoverAngles_affine
#print axioms allCoverAngles_deck_shifts
#print axioms global_real_angle_iff_zero_winding
#print axioms actual_radian_gauge_exp_real_angle_iff
#print axioms windingGauge_inverse_on_actual_coordinates
#print axioms inverseLift_hasFDerivAt
#print axioms actual_inverseGauge_fiber_pullback
end CannasHarness.Chapter25ActualTorusWindingGauge

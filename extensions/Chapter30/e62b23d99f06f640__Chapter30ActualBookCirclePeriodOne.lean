import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The exact period-one convention of Cannas, Ch.30 p.195.
The model of the stock Lie group Circle is not changed. Instead,
the derivative of the actual curve exp(2π i t) identifies its
one-dimensional real tangent space with ℝ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30BookCircle

abbrev StockCircleModel := EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IK" => 𝓘(ℝ,ℂ)
attribute [local instance] finrank_real_complex_fact'

/-- The original period-one circle curve, not a renamed radian curve. -/
def actualBookCircleExp (t : ℝ) : Circle := Circle.exp (2*Real.pi*t)

theorem actual_book_circle_exp_zero : actualBookCircleExp 0=1 := by
  simp [actualBookCircleExp]

theorem actual_book_circle_exp_add (s t : ℝ) :
    actualBookCircleExp (s+t)=actualBookCircleExp s*actualBookCircleExp t := by
  simp only [actualBookCircleExp,mul_add,Circle.exp_add]

theorem actual_book_circle_exp_surjective : Surjective actualBookCircleExp := by
  intro z
  obtain ⟨s,hs⟩ := Circle.exp_surjective z
  have hr : (2:ℝ)*Real.pi≠0 := by positivity
  refine ⟨s/(2*Real.pi),?_⟩
  change Circle.exp (2*Real.pi*(s/(2*Real.pi)))=z
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hr,hs]

/-- The exact kernel is ℤ. Thus one is the primitive positive
period; this includes the absence of any smaller hidden period. -/
theorem actual_book_circle_exp_eq_one_iff (t : ℝ) :
    actualBookCircleExp t=1 ↔ ∃ n : ℤ, t=(n:ℝ) := by
  change Circle.exp (2*Real.pi*t)=1 ↔ _
  rw [Circle.exp_eq_one]
  have hR : (2:ℝ)*Real.pi≠0 := by positivity
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,mul_left_cancel₀ hR (hn.trans (mul_comm _ _))⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,mul_comm _ _⟩

theorem actual_book_circle_exp_smooth : ContMDiff IR IC ∞ actualBookCircleExp := by
  have h : ContMDiff IR IR ∞ (fun t : ℝ => (2*Real.pi)*t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  exact contMDiff_circleExp.comp h

/-- The actual 2πi multiplier from the author's convention. -/
def actualBookCircleImaginaryConstant : ℂ := ((2*Real.pi:ℝ):ℂ)*Complex.I

theorem actual_book_circle_imaginary_constant_ne_zero :
    actualBookCircleImaginaryConstant≠0 := by
  have h : (2:ℝ)*Real.pi≠0 := by positivity
  exact mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero

/-- In the original ambient complex plane, the curve really has
the indicated generator. No fixed coordinate of the stock sphere
chart is assumed to have value 1. -/
theorem actual_book_circle_ambient_jet :
    HasDerivAt (fun t : ℝ => (actualBookCircleExp t:ℂ))
      actualBookCircleImaginaryConstant 0 := by
  let c := actualBookCircleImaginaryConstant
  have hL : HasDerivAt (fun z : ℂ => z*c) c 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℂ)).mul_const c
  have hC : HasDerivAt (fun z : ℂ => Complex.exp (z*c)) c 0 := by
    simpa only [zero_mul,Complex.exp_zero,one_mul,Function.comp_def] using
      (Complex.hasDerivAt_exp ((0:ℂ)*c)).comp (0:ℂ) hL
  have hR : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*c)) c 0 :=
    HasDerivAt.comp_ofReal (z:=0) (by simpa only [Complex.ofReal_zero] using hC)
  convert hR using 1
  funext t
  change (Circle.exp (2*Real.pi*t):ℂ)=_
  rw [Circle.coe_exp,Complex.ofReal_mul]
  congr 1
  change (_*_) * Complex.I = (t:ℂ)*(((2*Real.pi:ℝ):ℂ)*Complex.I)
  ring

def actualBookCircleGenerator : StockCircleModel :=
  mfderiv IR IC actualBookCircleExp 0 (1:ℝ)

/-- The native jet of the actual period-one circle at the
identity maps to the true vector 2πi under the actual inclusion. -/
theorem actual_book_circle_generator_ambient :
    (show StockCircleModel→L[ℝ] ℂ from mfderiv IC IK
      (fun z : Circle => (z:ℂ)) (1:Circle)) actualBookCircleGenerator=
        actualBookCircleImaginaryConstant := by
  let c : Circle→ℂ := fun z => (z:ℂ)
  have hc : ContMDiff IC IK ∞ c := contMDiff_coe_sphere
  let L : StockCircleModel→L[ℝ] ℂ := mfderiv IC IK c (actualBookCircleExp 0)
  let J : ℝ→L[ℝ] StockCircleModel := mfderiv IR IC actualBookCircleExp 0
  let A : ℝ→L[ℝ] ℂ := mfderiv IR IK (c ∘ actualBookCircleExp) 0
  have hA : A=L.comp J := mfderiv_comp (0:ℝ) (hc.mdifferentiableAt (by simp))
    (actual_book_circle_exp_smooth.mdifferentiableAt (by simp))
  have hL : L=(show StockCircleModel→L[ℝ]ℂ from mfderiv IC IK c (1:Circle)) := by
    dsimp only [L]
    rw [actual_book_circle_exp_zero]
  have hJet : A 1=actualBookCircleImaginaryConstant := by
    have h := (actual_book_circle_ambient_jet.hasFDerivAt.hasMFDerivAt).mfderiv
    change A=(ContinuousLinearMap.toSpanSingleton ℝ actualBookCircleImaginaryConstant) at h
    rw [h,ContinuousLinearMap.toSpanSingleton_apply_one]
  have h := congrArg (fun T : ℝ→L[ℝ]ℂ => T 1) hA
  change A 1=L actualBookCircleGenerator at h
  rw [hJet,hL] at h
  exact h.symm

theorem actual_book_circle_generator_ne_zero : actualBookCircleGenerator≠0 := by
  intro h0
  have hn := actual_book_circle_generator_ambient
  rw [h0,map_zero] at hn
  exact actual_book_circle_imaginary_constant_ne_zero hn.symm

/-- The period-one identification of the genuine stock tangent
space is obtained from its nonzero native jet and dimension one. -/
def actualBookCircleLieCoordinate : ℝ ≃L[ℝ] StockCircleModel := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ actualBookCircleGenerator
  have hdim : Module.finrank ℝ StockCircleModel=1 := by simp [StockCircleModel]
  have hspan : ∀ u : StockCircleModel, ∃ t : ℝ, t • actualBookCircleGenerator=u :=
    (finrank_eq_one_iff_of_nonzero' actualBookCircleGenerator actual_book_circle_generator_ne_zero).mp hdim
  have hI : Injective L := smul_left_injective ℝ actual_book_circle_generator_ne_zero
  have hS : Surjective L := hspan
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv

theorem actual_book_circle_lie_coordinate_apply (t : ℝ) :
    actualBookCircleLieCoordinate t=t • actualBookCircleGenerator := rfl

/-- The normalized coordinate is literally the derivative of
the original period-one map, including its positive sign. -/
theorem actual_book_circle_lie_coordinate_derivative :
    actualBookCircleLieCoordinate.toContinuousLinearMap=
      (show ℝ→L[ℝ] StockCircleModel from mfderiv IR IC actualBookCircleExp 0) := by
  let J : ℝ→L[ℝ] StockCircleModel := mfderiv IR IC actualBookCircleExp 0
  apply ContinuousLinearMap.ext
  intro t
  change actualBookCircleLieCoordinate t=J t
  rw [actual_book_circle_lie_coordinate_apply]
  change t • J 1=J t
  rw [←map_smul,smul_eq_mul,mul_one]

#print axioms actual_book_circle_exp_zero
#print axioms actual_book_circle_exp_add
#print axioms actual_book_circle_exp_surjective
#print axioms actual_book_circle_exp_eq_one_iff
#print axioms actual_book_circle_exp_smooth
#print axioms actual_book_circle_ambient_jet
#print axioms actual_book_circle_generator_ambient
#print axioms actual_book_circle_generator_ne_zero
#print axioms actualBookCircleLieCoordinate
#print axioms actual_book_circle_lie_coordinate_derivative
end CannasHarness.Smooth.Ch30BookCircle

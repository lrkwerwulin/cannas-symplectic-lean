import CannasHarness.HW23ActualRadianMovingChartJet
import CannasHarness.HW23ActualFixedRadiusBoundaryContinuity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The signed ordinary-chart two-slot derivative of the actual
metric-normalized negative moment primitive. The genuine local
pullback-invariance relation is a separate premise, and not an
assumed exterior-derivative identity. No global integration data. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianMovingChartJet
open CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem realPlaneSkewBilinear_zero_of_nonzeroContraction
    (e : E ≃ₗᵢ[ℝ] ℂ) (L : E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ v w : E, L v w = -L w v)
    (x : E) (hx : x ≠ 0) (hZero : ∀ v : E, L x v = 0) :
    ∀ u v : E, L u v = 0 := by
  let a := e.symm (1:ℂ)
  let b := e.symm Complex.I
  have hSplit (v : E) : v = (e v).re • a + (e v).im • b := by
    apply e.injective
    rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply,
      Complex.real_smul,Complex.real_smul,mul_one]
    exact (Complex.re_add_im (e v)).symm
  have hDiag (v : E) : L v v = 0 := by linarith only [hSkew v v]
  have hEq₁ : (e x).re * L a b = 0 := by
    calc
      _ = L ((e x).re • a + (e x).im • b) b := by
        simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hDiag,mul_zero,add_zero]
      _ = L x b := congrArg (fun v : E => L v b) (hSplit x).symm
      _ = 0 := hZero b
  have hEq₂ : (e x).im * L b a = 0 := by
    calc
      _ = L ((e x).re • a + (e x).im • b) a := by
        simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hDiag,mul_zero,zero_add]
      _ = L x a := congrArg (fun v : E => L v a) (hSplit x).symm
      _ = 0 := hZero a
  have hAB : L a b = 0 := by
    by_cases hRe : (e x).re = 0
    · have hIm : (e x).im ≠ 0 := by
        intro h
        apply hx
        apply e.injective
        rw [map_zero]
        exact Complex.ext hRe h
      have hBA := (mul_eq_zero.mp hEq₂).resolve_left hIm
      rw [hSkew a b,hBA,neg_zero]
    · exact (mul_eq_zero.mp hEq₁).resolve_left hRe
  have hBA : L b a = 0 := by rw [hSkew b a,hAB,neg_zero]
  intro u v
  calc
    L u v = L ((e u).re • a + (e u).im • b)
        ((e v).re • a + (e v).im • b) := by
      exact congrArg₂ (fun u v : E => L u v) (hSplit u) (hSplit v)
    _ = 0 := by
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hDiag,hAB,hBA,mul_zero,add_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
variable (p : M)
local notation "c" => extChartAt IE p

/-- The normalized covector in the literal original ordinary chart,
using the same pullback metric and the actual coordinate generator. -/
def actualRadianChartNormalizedCovector (G : M → E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    E →L[ℝ] ℝ :=
  let X := actualRadianChartField p z
  (ordinaryChartMetric p G z X X)⁻¹ • ordinaryChartMetric p G z X

/-- This coefficient is the pullback of the same intrinsic
normalization used to evaluate the true clockwise line integral. -/
theorem actualRadianChartNormalizedCovector_is_pullback
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (y v : E) (hy : y ∈ (c).target) :
    actualRadianChartNormalizedCovector p G y v =
      actualNativeNormalizedCovector G ((c).symm y) (ordinaryChartInverseD p y v) := by
  rw [actualNativeNormalizedCovector_pullback p hA G y hy]
  simp only [actualRadianChartNormalizedCovector,smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Ordinary signed two-slot exterior derivative of the already
measured -μθ on an actual nonfixed target point. The Hamiltonian
equation is supplied in the chart with dμ = Ω(X,·). The only
invariance premise is literal preservation under the true short
radian flow of the chart-normalized one-form; its infinitesimal
form and the two-slot exterior identity are conclusions. -/
theorem actualChartMinusMomentPrimitive_signedDerivative
    (e : E ≃ₗᵢ[ℝ] ℂ) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (y : E) (hy : y ∈ (c).target)
    (hMove : actualNativeRadianField (E := E) ((c).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((c).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) y)
    (hMu : DifferentiableAt ℝ (fun z => μ ((c).symm z)) y)
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hSkew : ∀ u v : E, Ω u v = -Ω v u)
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((c).symm z)) y v =
      Ω (actualRadianChartField p y) v)
    (hInv : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : E,
      actualRadianChartNormalizedCovector p G (actualRadianActionInChart p (t,y))
          (fderiv ℝ (fun z => actualRadianActionInChart p (t,z)) y v) =
        actualRadianChartNormalizedCovector p G y v) :
    let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    ∀ u v : E, fderiv ℝ β y u v - fderiv ℝ β y v u = Ω u v := by
  let X : E → E := actualRadianChartField (E := E) p
  let B := ordinaryChartMetric p G
  let θ := actualRadianChartNormalizedCovector p G
  let m := fun z : E => μ ((c).symm z)
  let β := fun z : E => -(m z) • θ z
  let b := fun z : E => B z (X z) (X z)
  have hX : DifferentiableAt ℝ X y :=
    (actualRadianChartField_smoothAt_target p hA y hy).differentiableAt (by simp)
  have hXX : X y ≠ 0 := by
    intro hh
    apply hMove
    rw [← ordinaryChartInverseD_map_radianField p hA y hy]
    change ordinaryChartInverseD p y (X y) = 0
    rw [hh,map_zero]
  have hb : b y ≠ 0 := by
    change B y (X y) (X y) ≠ 0
    rw [ordinaryChartMetric_apply,ordinaryChartInverseD_map_radianField p hA y hy]
    exact (hPos _ hMove).ne'
  have hbD : DifferentiableAt ℝ b y := (hMetric.clm_apply hX).clm_apply hX
  have hθ : DifferentiableAt ℝ θ y := (hbD.inv hb).smul (hMetric.clm_apply hX)
  have hNorm : ∀ᶠ z : E in 𝓝 y, θ z (X z) = 1 := by
    filter_upwards [hbD.continuousAt.eventually_ne hb] with z hz
    change (b z)⁻¹ * b z = 1
    exact inv_mul_cancel₀ hz
  have hOne : θ y (X y) = 1 := hNorm.self_of_nhds
  have hNormD := (hθ.hasFDerivAt.clm_apply hX.hasFDerivAt).fderiv
  have hNX (v : E) : θ y (fderiv ℝ X y v) + fderiv ℝ θ y v (X y) = 0 := by
    have hconst : HasFDerivAt (fun _ : E => (1:ℝ)) (0 : E →L[ℝ] ℝ) y := hasFDerivAt_const _ _
    have hZ := (hconst.congr_of_eventuallyEq hNorm).fderiv
    rw [hZ] at hNormD
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) hNormD.symm
  let F : ℝ × E → E := actualRadianActionInChart (E := E) p
  have hF0 : F (0,y) = y := (actualRadianActionInChart_zero_and_timeDerivative p hA y hy).1
  have hTime := (actualRadianActionInChart_zero_and_timeDerivative p hA y hy).2
  have hSpace0 : fderiv ℝ (fun z : E => F (0,z)) y = ContinuousLinearMap.id ℝ E := by
    have he : (fun z : E => F (0,z)) =ᶠ[𝓝 y] id := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with z hz
      exact (actualRadianActionInChart_zero_and_timeDerivative p hA z hz).1
    rw [he.fderiv_eq,fderiv_id]
  have hActInv (v : E) : fderiv ℝ θ y (X y) v + θ y (fderiv ℝ X y v) = 0 := by
    have hd := actualRadianActionInChart_spaceJet_timeDerivative p hA y hy v
    have hθ' : HasFDerivAt θ (fderiv ℝ θ y) (F (0,y)) := by
      rw [hF0]
      exact hθ.hasFDerivAt
    have hδ := (hθ'.comp_hasDerivAt (0:ℝ) hTime).clm_apply hd
    change HasDerivAt (fun t => θ (F (t,y)) (fderiv ℝ (fun z : E => F (t,z)) y v))
      (fderiv ℝ θ y (X y) (fderiv ℝ (fun z : E => F (0,z)) y v) +
        θ (F (0,y)) (fderiv ℝ X y v)) 0 at hδ
    rw [hSpace0,hF0,id_apply] at hδ
    have he : (fun t : ℝ => θ (F (t,y)) (fderiv ℝ (fun z : E => F (t,z)) y v)) =ᶠ[𝓝 0]
        (fun _ => θ y v) := hInv.mono (fun _ ht => ht v)
    exact hδ.unique ((hasDerivAt_const 0 (θ y v)).congr_of_eventuallyEq he)
  have hTheta (v : E) : fderiv ℝ θ y (X y) v = fderiv ℝ θ y v (X y) := by
    linarith only [hActInv v,hNX v]
  have hmD : DifferentiableAt ℝ m y := hMu
  have hβD := (hmD.hasFDerivAt.neg.smul hθ.hasFDerivAt).fderiv
  have hProd (u v : E) : fderiv ℝ β y u v =
      -(m y)*fderiv ℝ θ y u v - (fderiv ℝ m y u)*θ y v := by
    rw [show fderiv ℝ β y = _ from hβD]
    simp only [add_apply,smul_apply,smulRight_apply,neg_apply,Pi.neg_apply,
      smul_eq_mul,neg_mul,sub_eq_add_neg]
  have hDiag : Ω (X y) (X y) = 0 := by linarith only [hSkew (X y) (X y)]
  have hμX : fderiv ℝ m y (X y) = 0 := (hHam (X y)).trans hDiag
  let D := fderiv ℝ β y
  let L : E →L[ℝ] E →L[ℝ] ℝ := (D - D.flip) - Ω
  have hL (u v : E) : L u v = D u v - D v u - Ω u v := by
    simp only [L,sub_apply,flip_apply]
  have hLskew (u v : E) : L u v = -L v u := by
    rw [hL,hL,hSkew u v]
    ring
  have hLZero (v : E) : L (X y) v = 0 := by
    rw [hL,show D (X y) v = _ from hProd (X y) v,
      show D v (X y) = _ from hProd v (X y),hμX,hTheta,hOne]
    have hh : fderiv ℝ m y v = Ω (X y) v := hHam v
    rw [hh]
    ring
  change ∀ u v : E, D u v - D v u = Ω u v
  intro u v
  have hZero := realPlaneSkewBilinear_zero_of_nonzeroContraction e L hLskew (X y) hXX hLZero u v
  rw [hL] at hZero
  exact sub_eq_zero.mp hZero

#print axioms actualRadianChartNormalizedCovector_is_pullback
#print axioms actualChartMinusMomentPrimitive_signedDerivative
end CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive

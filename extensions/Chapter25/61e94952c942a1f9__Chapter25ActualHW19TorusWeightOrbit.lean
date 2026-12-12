import CannasHarness.Chapter25ActualHW19TorusWeightAction
import CannasHarness.Chapter28ActualStockPeriodExponentialJet

/-! Radian-normalized actual fundamental vectors of the original weighted
action. The 2π scale of the native period-one exponential is accounted
for by an independently proved coordinate conversion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function ContinuousLinearMap
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K : Type} [Fintype K]
local notation "V" => (K → ℂ)
local notation "U" => (K → ℝ)
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iᵁ" => 𝓘(ℝ,U)
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)

/-- Actual (bijective) period-one exponential differential, with its
inverse made continuous by finite dimension. -/
def stockPeriodNativeEquiv (K : Type) [Fintype K] : (K → ℝ) ≃L[ℝ] CircleProductModel K :=
  (LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K := K)).toLinearMap
    actualStockPeriodExponentialJet_bijective).toContinuousLinearEquiv

/-- Radians per unit time in each coordinate, as in the book. -/
def actualBookRadianCoords (K : Type) [Fintype K] :
    CircleProductModel K →L[ℝ] (K → ℝ) :=
  (2 * Real.pi) • (stockPeriodNativeEquiv K).symm.toContinuousLinearMap

theorem actualBookRadianCoords_on_periodJet (v : U) :
    actualBookRadianCoords K (actualStockPeriodExponentialJet v) =
      (2 * Real.pi) • v := by
  change (2 * Real.pi) • (stockPeriodNativeEquiv K).symm ((stockPeriodNativeEquiv K) v) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Native Lie tangent corresponding to a specified radian velocity. -/
def actualNativeRadianTangent (v : U) : B :=
  actualStockPeriodExponentialJet ((2 * Real.pi)⁻¹ • v)

theorem actualBookRadianCoords_radianTangent (v : U) :
    actualBookRadianCoords K (actualNativeRadianTangent v) = v := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [actualNativeRadianTangent,actualBookRadianCoords_on_periodJet,smul_smul,mul_inv_cancel₀ hp,
    one_smul]

/-- The specified radian tangent is literally the derivative of the
book's coordinate exponential curve. -/
theorem actualNativeRadianTangent_initialDerivative (v : U) :
    HasMFDerivAt Iᴿ Iᵀ (fun t : ℝ => fun i => Circle.exp (t * v i)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualNativeRadianTangent v)) := by
  let w : U := (2 * Real.pi)⁻¹ • v
  let a : ℝ → U := fun t => t • w
  let e : U → T := actualStockPeriodExp
  have ha : HasMFDerivAt Iᴿ Iᵁ a 0 (ContinuousLinearMap.toSpanSingleton ℝ w) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).hasFDerivAt).hasMFDerivAt
  have he := (actualStockPeriodExp_native_smooth (K := K)).mdifferentiableAt
    (x := a 0) (by simp)
  have h := he.hasMFDerivAt.comp (0 : ℝ) ha
  have h₀ : a 0 = 0 := zero_smul _ _
  change HasMFDerivAt Iᴿ Iᵀ (e ∘ a) 0
    ((mfderiv Iᵁ Iᵀ e (a 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ w)) at h
  rw [h₀,ContinuousLinearMap.comp_toSpanSingleton] at h
  have hExp : e ∘ a = fun t : ℝ => fun i => Circle.exp (t * v i) := by
    funext t i
    change Circle.exp (2 * Real.pi * (t * ((2 * Real.pi)⁻¹ * v i))) = _
    have hp : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [show 2 * Real.pi * (t * ((2 * Real.pi)⁻¹ * v i)) =
      (2 * Real.pi * (2 * Real.pi)⁻¹) * (t * v i) by ring,
      mul_inv_cancel₀ hp,one_mul]
  rw [hExp] at h
  exact h

/-- Literal book signed infinitesimal action in original complex
coordinates, evaluated on the actual period-one tangent. -/
theorem actualWeightedTorusFundamental_on_periodJet (k : K → ℤ) (v : U) (z : V) :
    (actualWeightedTorusAction k).fundamental (actualStockPeriodExponentialJet v) z =
      fun i => (((k i : ℝ) * (2 * Real.pi * v i) : ℝ) : ℂ) * Complex.I * z i := by
  let e : U → T := actualStockPeriodExp
  let a : ℝ → U := fun t => t • v
  let O : T → V := fun g => (actualWeightedTorusAction k).action g z
  have ha : HasMFDerivAt Iᴿ Iᵁ a 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have he := (actualStockPeriodExp_native_smooth (K := K)).mdifferentiableAt
    (x := a 0) (by simp)
  have hO : ContMDiff Iᵀ Iᵛ ∞ O :=
    (actualWeightedTorusAction k).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ho := hO.mdifferentiableAt (x := e (a 0)) (by simp)
  have h := (ho.hasMFDerivAt.comp (a 0) he.hasMFDerivAt).comp (0 : ℝ) ha
  have hCal : HasDerivAt ((O ∘ e) ∘ a)
      (fun i => (((k i : ℝ) * (2 * Real.pi * v i) : ℝ) : ℂ) * Complex.I * z i) 0 := by
    change HasFDerivAt ((O ∘ e) ∘ a) (ContinuousLinearMap.toSpanSingleton ℝ
      (fun i => (((k i : ℝ) * (2 * Real.pi * v i) : ℝ) : ℂ) * Complex.I * z i)) 0
    apply hasFDerivAt_pi'.mpr
    intro i
    have heq : (fun t => ((O ∘ e) ∘ a) t i) =
        (fun t : ℝ =>
          Complex.exp ((((k i : ℝ) * (2 * Real.pi * (t * v i)) : ℝ) : ℂ) * Complex.I) * z i) := by
      funext t
      change ((Circle.exp (2 * Real.pi * (t * v i)) ^ k i : Circle) : ℂ) * z i = _
      rw [←Circle.exp_intCast_mul,Circle.coe_exp]
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ => (k i : ℝ) * (2 * Real.pi * (t * v i)))
        ((k i : ℝ) * (2 * Real.pi * v i)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_mul (2 * Real.pi)).const_mul
        (k i : ℝ))
    rw [ContinuousLinearMap.comp_toSpanSingleton]
    simpa using ((hd.ofReal_comp.mul_const Complex.I).cexp.mul_const (z i)).hasFDerivAt
  have hd := h.hasFDerivAt.hasDerivAt.unique hCal
  have ha0 : a 0 = 0 := zero_smul _ _
  have h1 : e (a 0) = (1 : T) := (congrArg e ha0).trans actualStockPeriodExp_zero
  change (mfderiv Iᵀ Iᵛ O (e (a 0)) : B →L[ℝ] V)
    ((mfderiv Iᵁ Iᵀ e (a 0) : U →L[ℝ] B) ((1 : ℝ) • v)) = _ at hd
  rw [h1,ha0,one_smul] at hd
  exact hd

/-- All native identity tangent vectors, not only a supplied list of
angular directions, satisfy the exact weighted book formula. -/
theorem actualWeightedTorusFundamental (k : K → ℤ) (X : B) (z : V) :
    (actualWeightedTorusAction k).fundamental X z =
      fun i => (((k i : ℝ) * (actualBookRadianCoords K X i) : ℝ) : ℂ) * Complex.I * z i := by
  obtain ⟨v,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
  rw [actualWeightedTorusFundamental_on_periodJet,actualBookRadianCoords_on_periodJet]
  rfl

/-- The inverse adjoint equation for the original commutative native
group, using the genuine derivative of its conjugation map. -/
theorem actualWeightedTorusAdjoint_id (g : T) (X : B) :
    adjointAtOne (D := B) g X = X := by
  have h : (fun h : T => g * h * g⁻¹) = id := by
    funext a
    change g * a * g⁻¹ = a
    rw [mul_comm g a,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [h,mfderiv_id]
  rfl

#print axioms stockPeriodNativeEquiv
#print axioms actualBookRadianCoords_on_periodJet
#print axioms actualBookRadianCoords_radianTangent
#print axioms actualNativeRadianTangent_initialDerivative
#print axioms actualWeightedTorusFundamental_on_periodJet
#print axioms actualWeightedTorusFundamental
#print axioms actualWeightedTorusAdjoint_id
end CannasHarness.Smooth.Ch25HW19Weights

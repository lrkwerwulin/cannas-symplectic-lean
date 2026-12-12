import CannasHarness.Chapter11HoferNativeReflectedCRLpTwoExtension
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A narrowly installed real inner product on the genuine stock
Lp(2): integrate the product of its actual representatives.
The norm, scalar operations and metric remain the stock ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14300000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_hofer_real_Lp_two_square_integrable
    (μ : Measure P) (x : NativeHoferCRRealLpTwo μ) : Integrable (fun z=>x z^2) μ := by
  have hLp : MemLp (x : P→ℝ) (2:ℝ≥0∞) μ := Lp.memLp x
  have h := hLp.norm_rpow (by norm_num) (by simp)
  have hexp : (2:ℝ≥0∞).toReal=2 := by norm_num
  rw [hexp,memLp_one_iff_integrable] at h
  simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem native_hofer_real_Lp_two_product_integrable
    (μ : Measure P) (x y : NativeHoferCRRealLpTwo μ) :
    Integrable (fun z=>x z*y z) μ := by
  have hSum : Integrable (fun z=>x z^2+y z^2) μ :=
    (native_hofer_real_Lp_two_square_integrable μ x).add (native_hofer_real_Lp_two_square_integrable μ y)
  have hMeas : AEStronglyMeasurable (fun z=>x z*y z) μ :=
    (Lp.aestronglyMeasurable x).mul (Lp.aestronglyMeasurable y)
  refine hSum.mono' hMeas (Eventually.of_forall fun z=>?_)
  rw [Real.norm_eq_abs,abs_mul]
  nlinarith [sq_nonneg (|x z|-|y z|),sq_abs (x z),sq_abs (y z),
    mul_nonneg (abs_nonneg (x z)) (abs_nonneg (y z))]

def nativeHoferRealLpTwoIntegralInner
    (μ : Measure P) (x y : NativeHoferCRRealLpTwo μ) : ℝ := ∫ z,x z*y z ∂μ

theorem native_hofer_real_Lp_two_stock_norm_sq
    (μ : Measure P) (x : NativeHoferCRRealLpTwo μ) :
    ‖x‖^2=nativeHoferRealLpTwoIntegralInner μ x x := by
  have hN := native_hofer_real_Lp_two_norm_toLp μ (x : P→ℝ) (Lp.memLp x)
  rw [Lp.toLp_coeFn] at hN
  have hI : 0≤∫ z,x z^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  rw [hN,Real.sq_sqrt hI]
  simp only [nativeHoferRealLpTwoIntegralInner,pow_two]

/-- Local structure only: the exact stock real Lp norm and module
structure, with no global instance override or change of Lp type. -/
@[implicit_reducible] def nativeHoferRealLpTwoInnerProductSpace (μ : Measure P) :
    InnerProductSpace ℝ (NativeHoferCRRealLpTwo μ) where
  toNormedSpace := inferInstance
  inner := nativeHoferRealLpTwoIntegralInner μ
  norm_sq_eq_re_inner := native_hofer_real_Lp_two_stock_norm_sq μ
  conj_inner_symm x y := by
    change (∫ z,y z*x z ∂μ)=∫ z,x z*y z ∂μ
    exact integral_congr_ae (Eventually.of_forall (fun z=>mul_comm (y z) (x z)))
  add_left x y w := by
    change (∫ z,((x+y : NativeHoferCRRealLpTwo μ) z)*w z ∂μ)=
      (∫ z,x z*w z ∂μ)+∫ z,y z*w z ∂μ
    calc
      _ = ∫ z,(x z+y z)*w z ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add x y] with z hz
        change (x+y : NativeHoferCRRealLpTwo μ) z=x z+y z at hz
        rw [hz]
      _ = _ := by
        simp_rw [add_mul]
        exact integral_add (native_hofer_real_Lp_two_product_integrable μ x w)
          (native_hofer_real_Lp_two_product_integrable μ y w)
  smul_left x y c := by
    change (∫ z,((c • x : NativeHoferCRRealLpTwo μ) z)*y z ∂μ)=c*∫ z,x z*y z ∂μ
    calc
      _ = ∫ z,c*(x z*y z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c x] with z hz
        change (c • x : NativeHoferCRRealLpTwo μ) z=c*x z at hz
        rw [hz,mul_assoc]
      _ = _ := integral_const_mul c _

theorem native_hofer_real_Lp_two_inner_is_integral_product
    (μ : Measure P) (x y : NativeHoferCRRealLpTwo μ) :
    letI := nativeHoferRealLpTwoInnerProductSpace μ
    ⟪x,y⟫_ℝ=(∫ z,x z*y z ∂μ) := rfl
#print axioms native_hofer_real_Lp_two_product_integrable
#print axioms native_hofer_real_Lp_two_stock_norm_sq
#print axioms nativeHoferRealLpTwoInnerProductSpace
end CannasHarness.Smooth.Ch11HoferNativeBoundary

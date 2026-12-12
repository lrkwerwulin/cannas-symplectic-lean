import CannasHarness.Chapter11HoferNativeReflectedCRActualInteriorKernel

/-! The weighted scalar square inequality uses only the three
genuine Bochner integrals. In particular, neither a weighted Lp
space nor a large new Young/Holder module is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 540000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

theorem native_hofer_CR_weighted_scalar_integral_square_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (a b : α→ℝ) (hB : 0≤b)
    (hb : Integrable b μ) (hab : Integrable (fun x=>b x*a x) μ)
    (haab : Integrable (fun x=>b x*a x^2) μ) :
    (∫ x,b x*a x ∂μ)^2≤(∫ x,b x ∂μ)*(∫ x,b x*a x^2 ∂μ) := by
  let J := ∫ x,b x*a x ∂μ
  let W := ∫ x,b x ∂μ
  let V := ∫ x,b x*a x^2 ∂μ
  change J^2≤W*V
  have hW : 0≤W := integral_nonneg hB
  have hPoly (k : ℝ) : 0≤V-2*k*J+k^2*W := by
    have hh : 0≤∫ x,b x*(a x-k)^2 ∂μ :=
      integral_nonneg (fun x=>mul_nonneg (hB x) (sq_nonneg _))
    have hFun : (fun x=>b x*(a x-k)^2)=(fun x=>(b x*a x^2-(2*k)*(b x*a x))+k^2*b x) := by
      funext x
      ring
    have i₁ := hab.const_mul (2*k)
    have i₂ := hb.const_mul (k^2)
    have hDiff : Integrable (fun x=>b x*a x^2-(2*k)*(b x*a x)) μ := haab.sub i₁
    rw [hFun,integral_add hDiff i₂,integral_sub haab i₁,integral_const_mul,integral_const_mul] at hh
    exact hh
  by_cases hzero : W=0
  · have hb₀ : b=ᵐ[μ] (0:α→ℝ) := (integral_eq_zero_iff_of_nonneg hB hb).mp hzero
    have hJ : J=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hb₀] with x hx
      change b x=0 at hx
      change b x*a x=0
      rw [hx,zero_mul]
    rw [hJ,hzero]
    norm_num
  · have hpos : 0<W := lt_of_le_of_ne hW (Ne.symm hzero)
    have h := mul_nonneg hpos.le (hPoly (J/W))
    have he : W*(V-2*(J/W)*J+(J/W)^2*W)=W*V-J^2 := by
      field_simp [hzero]
      ring
    rw [he] at h
    exact sub_nonneg.mp h

#print axioms native_hofer_CR_weighted_scalar_integral_square_le
end CannasHarness.Smooth.Ch11HoferNativeBoundary

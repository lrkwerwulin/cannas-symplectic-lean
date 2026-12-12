import CannasHarness.Chapter11HoferNativeCRC1RectangleByParts

/-! A real scalar L² pairing estimate using the nonnegative integral
of a square, with no Hilbert-space import. The contractive component
of either actual derivative is bounded by the verified vector
gradient energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12600000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_rectangle_scalar_integral_mul_sq_le
    (u v : P→ℝ) (a b c d : ℝ)
    (hu : ContinuousOn u (nativeHoferCRClosedRectangle a b c d))
    (hv : ContinuousOn v (nativeHoferCRClosedRectangle a b c d)) :
    (nativeHoferCRRectIntegral a b c d (fun z=>u z*v z))^2≤
      nativeHoferCRRectIntegral a b c d (fun z=>u z^2) *
        nativeHoferCRRectIntegral a b c d (fun z=>v z^2) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let U := ∫ z,u z^2 ∂μ
  let V := ∫ z,v z^2 ∂μ
  let J := ∫ z,u z*v z ∂μ
  change J^2≤U*V
  have hiU := native_hofer_CR_rectangle_integrable a b c d _ (hu.pow 2)
  have hiV := native_hofer_CR_rectangle_integrable a b c d _ (hv.pow 2)
  have hiJ := native_hofer_CR_rectangle_integrable a b c d _ (hu.mul hv)
  have hSeen : 0≤V := integral_nonneg (fun _=>sq_nonneg _)
  have hPoly (k : ℝ) : 0≤U - 2*k*J + k^2*V := by
    have h := integral_nonneg (μ:=μ) (f:=fun z=>(u z-k*v z)^2) (fun _=>sq_nonneg _)
    have hEq : (fun z=>(u z-k*v z)^2) =
        fun z=>(u z^2-(2*k)*(u z*v z))+k^2*(v z^2) := by
      funext z
      ring
    have hAdd := integral_add (μ:=μ) (f:=fun z=>u z^2-(2*k)*(u z*v z))
      (g:=fun z=>k^2*(v z^2)) (hiU.sub (hiJ.const_mul (2*k))) (hiV.const_mul (k^2))
    have hSub := integral_sub (μ:=μ) (f:=fun z=>u z^2) (g:=fun z=>(2*k)*(u z*v z))
      hiU (hiJ.const_mul (2*k))
    rw [hEq,hAdd,hSub,integral_const_mul,integral_const_mul] at h
    exact h
  by_cases hzero : V=0
  · have hJ : J=0 := by
      by_contra! hne
      let k := (U+1)/(2*J)
      have hk : 2*k*J=U+1 := by
        dsimp [k]
        field_simp
      have hh := hPoly k
      rw [hk,hzero,mul_zero,add_zero] at hh
      linarith
    simp only [hJ,hzero,mul_zero,zero_pow (by decide : 2≠0),le_refl]
  · have hPos : 0<V := lt_of_le_of_ne hSeen (Ne.symm hzero)
    have hh := mul_nonneg hSeen (hPoly (J/V))
    have he : V*(U-2*(J/V)*J+(J/V)^2*V)=U*V-J^2 := by
      field_simp
      ring
    rw [he] at hh
    exact sub_nonneg.mp hh

/-- No inner-product structure on the max-norm target is used.
A norm-one real projection is dominated by the actual four-coordinate
sum, and either true domain partial contributes to the total. -/
theorem native_hofer_CR_component_partial_energy_le
    (w : P→W) (hw : ContDiff ℝ 1 w) (ℓ : W→L[ℝ]ℝ) (hℓ : ‖ℓ‖≤1)
    (v : P) (hv : v=domainS∨v=domainT) (a b c d : ℝ) :
    nativeHoferCRRectIntegral a b c d (fun z=>(fderiv ℝ (fun x=>ℓ (w x)) z v)^2)≤
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w) := by
  let u : P→ℝ := fun x=>ℓ (w x)
  have hu : ContDiff ℝ 1 u := ℓ.contDiff.comp hw
  have hA := (native_hofer_CR_C1_partial_continuous u hu v).pow 2
  have hG := native_hofer_CR_C1_test_gradient_square_continuous w hw
  exact integral_mono (native_hofer_CR_rectangle_integrable a b c d _ hA.continuousOn)
    (native_hofer_CR_rectangle_integrable a b c d _ hG.continuousOn) (fun z=>by
      have hd : fderiv ℝ u z = ℓ.comp (fderiv ℝ w z) :=
        (ℓ.hasFDerivAt.comp z (hw.differentiable one_ne_zero z).hasFDerivAt).fderiv
      let x := fderiv ℝ w z v
      have he : ‖ℓ x‖≤‖x‖ := ((ℓ.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hℓ (norm_nonneg x))).trans_eq (one_mul _)
      have hq : (ℓ x)^2≤nativeHoferCRCoordSquare x := by
        have hs := (sq_le_sq₀ (norm_nonneg (ℓ x)) (norm_nonneg x)).mpr he
        rw [Real.norm_eq_abs,sq_abs] at hs
        exact hs.trans (native_hofer_CR_four_coordinate_square_bounds x).1
      change (fderiv ℝ u z v)^2≤nativeHoferCRTestGradientSquare w z
      rw [hd]
      change (ℓ x)^2≤nativeHoferCRTestGradientSquare w z
      apply hq.trans
      have hN (x : W) : 0≤nativeHoferCRCoordSquare x :=
        (sq_nonneg ‖x‖).trans (native_hofer_CR_four_coordinate_square_bounds x).1
      rcases hv with h | h
      · change nativeHoferCRCoordSquare (fderiv ℝ w z v)≤
          nativeHoferCRCoordSquare (fderiv ℝ w z domainS)+nativeHoferCRCoordSquare (fderiv ℝ w z domainT)
        rw [h]
        exact le_add_of_nonneg_right (hN _)
      · change nativeHoferCRCoordSquare (fderiv ℝ w z v)≤
          nativeHoferCRCoordSquare (fderiv ℝ w z domainS)+nativeHoferCRCoordSquare (fderiv ℝ w z domainT)
        rw [h]
        exact le_add_of_nonneg_left (hN _))
#print axioms native_hofer_CR_rectangle_scalar_integral_mul_sq_le
#print axioms native_hofer_CR_component_partial_energy_le
end CannasHarness.Smooth.Ch11HoferNativeBoundary

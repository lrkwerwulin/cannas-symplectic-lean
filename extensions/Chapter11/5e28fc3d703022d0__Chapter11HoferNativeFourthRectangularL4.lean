import CannasHarness.Chapter11HoferNativeFourthRealLineL4

/-! True L⁴ estimate for real cut-off components on an oriented
finite source rectangle. The two genuine square estimates are
multiplied before the product-measure integral is taken. No stock
Sobolev density, Hessian existence, or smooth-limit conclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_actual_rectangle_L4_from_directional_energy
    (u qₛ qₜ : P→ℝ) (hu : Continuous u) (hs : Continuous qₛ) (ht : Continuous qₜ)
    (hS : ∀ x y,HasDerivAt (fun z=>u (z,y)) (qₛ (x,y)) x)
    (hT : ∀ x y,HasDerivAt (fun z=>u (x,z)) (qₜ (x,y)) y)
    (a b c d : ℝ) (hL : ∀ y∈Icc c d,u (a,y)=0) (hB : ∀ x∈Icc a b,u (x,c)=0) :
    nativeHoferCRRectIntegral a b c d (fun z=>(u z)^4)≤
      nativeHoferCRRectIntegral a b c d (fun z=>(u z)^2+(qₛ z)^2)*
        nativeHoferCRRectIntegral a b c d (fun z=>(u z)^2+(qₜ z)^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let τ := (volume : Measure ℝ).restrict (Ioc c d)
  let A : P→ℝ := fun z=>(u z)^2+(qₛ z)^2
  let B : P→ℝ := fun z=>(u z)^2+(qₜ z)^2
  let F : ℝ→ℝ := fun y=>∫ x,A (x,y) ∂μ
  let G : ℝ→ℝ := fun x=>∫ y,B (x,y) ∂τ
  have hR : μ.prod τ=nativeHoferCRRectMeasure a b c d := Measure.prod_restrict _ _
  have hAi : Integrable A (μ.prod τ) := by
    rw [hR]
    exact native_hofer_CR_rectangle_integrable _ _ _ _ A ((hu.pow 2).add (hs.pow 2)).continuousOn
  have hBi : Integrable B (μ.prod τ) := by
    rw [hR]
    exact native_hofer_CR_rectangle_integrable _ _ _ _ B ((hu.pow 2).add (ht.pow 2)).continuousOn
  have hFi : Integrable F τ := hAi.integral_prod_right
  have hGi : Integrable G μ := hBi.integral_prod_left
  have hG (x : ℝ) : 0≤G x :=
    integral_nonneg (fun y=>add_nonneg (sq_nonneg (u (x,y))) (sq_nonneg (qₜ (x,y))))
  have hLocal (z : P) (hz : z∈nativeHoferCRTestRectangle a b c d) : (u z)^4≤G z.1*F z.2 := by
    have hx : z.1∈Icc a b := Ioc_subset_Icc_self hz.1
    have hy : z.2∈Icc c d := Ioc_subset_Icc_self hz.2
    have hX : (u z)^2≤F z.2 :=
      native_hofer_real_line_left_zero_square_le_actual_energy
        (fun t=>u (t,z.2)) (fun t=>qₛ (t,z.2))
        (hu.comp (continuous_id.prodMk continuous_const)) (hs.comp (continuous_id.prodMk continuous_const))
        (fun t=>hS t z.2) a b z.1 hx (hL z.2 hy)
    have hY : (u z)^2≤G z.1 :=
      native_hofer_real_line_left_zero_square_le_actual_energy
        (fun t=>u (z.1,t)) (fun t=>qₜ (z.1,t))
        (hu.comp (continuous_const.prodMk continuous_id)) (ht.comp (continuous_const.prodMk continuous_id))
        (fun t=>hT z.1 t) c d z.2 hy (hB z.1 hx)
    calc
      _=(u z)^2*(u z)^2 := by ring
      _≤_ := mul_le_mul hY hX (sq_nonneg _) (hG _)
  have hMul : Integrable (fun z : P=>G z.1*F z.2) (μ.prod τ) := hGi.mul_prod hFi
  have h4 : Integrable (fun z=>(u z)^4) (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable _ _ _ _ _ (hu.pow 4).continuousOn
  have hMulW : IntegrableOn (fun z : P=>G z.1*F z.2) (nativeHoferCRTestRectangle a b c d) ν := by
    change Integrable _ (nativeHoferCRRectMeasure a b c d)
    rw [←hR]
    exact hMul
  have hLe := setIntegral_mono_on (μ:=ν) h4 hMulW (native_hofer_CR_rectangle_measurable a b c d) hLocal
  unfold nativeHoferCRRectIntegral
  refine hLe.trans_eq ?_
  change (∫ z,G z.1*F z.2 ∂nativeHoferCRRectMeasure a b c d)=_
  rw [←hR,integral_prod_mul,←integral_prod B hBi,←integral_prod_symm A hAi]
  exact mul_comm _ _

theorem native_hofer_actual_C1_rectangle_L4_from_true_gradient
    (u : P→ℝ) (hu : ContDiff ℝ 1 u)
    (a b c d : ℝ) (hL : ∀ y∈Icc c d,u (a,y)=0) (hB : ∀ x∈Icc a b,u (x,c)=0) :
    nativeHoferCRRectIntegral a b c d (fun z=>(u z)^4)≤
      nativeHoferCRRectIntegral a b c d (fun z=>(u z)^2+(fderiv ℝ u z domainS)^2)*
        nativeHoferCRRectIntegral a b c d (fun z=>(u z)^2+(fderiv ℝ u z domainT)^2) := by
  have hD (e : P) : Continuous (fun z=>fderiv ℝ u z e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  apply native_hofer_actual_rectangle_L4_from_directional_energy _ _ _ hu.continuous (hD domainS) (hD domainT)
  · intro x y
    have h := (hu.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    simpa only [domainS,Function.comp_def,id_eq] using h
  · intro x y
    have h := (hu.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    simpa only [domainT,Function.comp_def,id_eq] using h
  · exact hL
  · exact hB

#print axioms native_hofer_actual_rectangle_L4_from_directional_energy
#print axioms native_hofer_actual_C1_rectangle_L4_from_true_gradient
end CannasHarness.Smooth.Ch11HoferNativeBoundary

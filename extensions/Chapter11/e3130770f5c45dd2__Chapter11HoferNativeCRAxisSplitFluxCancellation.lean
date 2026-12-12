import CannasHarness.Chapter11HoferNativeCRLocalC1RectangleFlux

/-! Real half-open rectangle split at the source axis. The two
normal fluxes cancel by the actual matching trace, and the two
tangential fluxes vanish independently at the outside faces. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15300000
set_option synthInstance.maxHeartbeats 770000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_cross_axis_integral_split
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f u w : P→E) (a b c d : ℝ) (ha : a≤0) (hb : 0≤b)
    (hl : EqOn f u (nativeHoferCRTestRectangle a 0 c d))
    (hr : EqOn f w (nativeHoferCRTestRectangle 0 b c d))
    (iu : Integrable u (nativeHoferCRRectMeasure a 0 c d))
    (iw : Integrable w (nativeHoferCRRectMeasure 0 b c d)) :
    Integrable f (nativeHoferCRRectMeasure a b c d) ∧
      (∫ z,f z ∂nativeHoferCRRectMeasure a b c d)=
        (∫ z,u z ∂nativeHoferCRRectMeasure a 0 c d)
          +(∫ z,w z ∂nativeHoferCRRectMeasure 0 b c d) := by
  let A := nativeHoferCRTestRectangle a 0 c d
  let B := nativeHoferCRTestRectangle 0 b c d
  let R := nativeHoferCRTestRectangle a b c d
  have hM₁ : MeasurableSet A := native_hofer_CR_rectangle_measurable a 0 c d
  have hM₂ : MeasurableSet B := native_hofer_CR_rectangle_measurable 0 b c d
  have hUnion : A∪B=R := by
    change (Ioc a 0×ˢIoc c d)∪(Ioc 0 b×ˢIoc c d)=Ioc a b×ˢIoc c d
    rw [←Set.union_prod,Ioc_union_Ioc_eq_Ioc ha hb]
  have hDis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge hz.1.2) hz'.1.1
  have hIu : IntegrableOn u A ν := iu
  have hIw : IntegrableOn w B ν := iw
  have hi₁ : IntegrableOn f A ν := hIu.congr_fun hl.symm hM₁
  have hi₂ : IntegrableOn f B ν := hIw.congr_fun hr.symm hM₂
  refine ⟨?_,?_⟩
  · change IntegrableOn f R ν
    rw [←hUnion]
    exact hi₁.union hi₂
  · change (∫ z in R,f z ∂ν)=(∫ z in A,u z ∂ν)+(∫ z in B,w z ∂ν)
    rw [←hUnion,setIntegral_union hDis hM₂ hi₁ hi₂,setIntegral_congr_fun hM₁ hl,setIntegral_congr_fun hM₂ hr]

theorem native_hofer_CR_cross_axis_matching_faces_flux_cancels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u w : P→E) {U : Set P} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U)
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (hUface : NativeHoferCRTestZeroFaces u a b c d) (hWface : NativeHoferCRTestZeroFaces w a b c d)
    (hSeam : ∀ t∈Icc c d,u (0,t)=w (0,t))
    (v : P) (hv : v=domainS∨v=domainT) :
    (∫ z,fderiv ℝ u z v ∂nativeHoferCRRectMeasure a 0 c d)
      +(∫ z,fderiv ℝ w z v ∂nativeHoferCRRectMeasure 0 b c d)=0 := by
  have hl : nativeHoferCRClosedRectangle a 0 c d⊆U :=
    (Set.prod_mono (Icc_subset_Icc le_rfl hb) subset_rfl).trans hRect
  have hr : nativeHoferCRClosedRectangle 0 b c d⊆U :=
    (Set.prod_mono (Icc_subset_Icc ha le_rfl) subset_rfl).trans hRect
  rcases hv with h | h
  · rw [h,native_hofer_CR_local_C1_normal_rectangle_flux u hU hu a 0 c d ha hl,
      native_hofer_CR_local_C1_normal_rectangle_flux w hU hw 0 b c d hb hr]
    have hL : (∫ t in Ioc c d,u (0,t)-u (a,t))=∫ t in Ioc c d,u (0,t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hUface.left t (Ioc_subset_Icc_self ht),sub_zero]
    have hR : (∫ t in Ioc c d,w (b,t)-w (0,t))=-(∫ t in Ioc c d,u (0,t)) := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs := Ioc_subset_Icc_self ht
      change w (b,t)-w (0,t)= -u (0,t)
      rw [hWface.right t hs,←hSeam t hs,zero_sub]
    rw [hL,hR,add_neg_cancel]
  · rw [h,native_hofer_CR_local_C1_tangent_rectangle_flux u hU hu a 0 c d hcd hl,
      native_hofer_CR_local_C1_tangent_rectangle_flux w hU hw 0 b c d hcd hr]
    have hside (x : P→E) (hFace : NativeHoferCRTestZeroFaces x a b c d) {i j : ℝ}
        (hij : Ioc i j⊆Icc a b) : (∫ s in Ioc i j,x (s,d)-x (s,c))=0 := by
      calc
        _ = ∫ s in Ioc i j,(0:E) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [hFace.upper s (hij hs),hFace.lower s (hij hs),sub_zero]
        _ = _ := integral_zero _ _
    rw [hside u hUface (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hb)),
      hside w hWface (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha le_rfl)),add_zero]
#print axioms native_hofer_CR_cross_axis_integral_split
#print axioms native_hofer_CR_cross_axis_matching_faces_flux_cancels
end CannasHarness.Smooth.Ch11HoferNativeBoundary

import CannasHarness.Chapter11HoferNativeCRActualFamilySharedHessianMixedEnergy

/-! The weak Hessian is constructed on the prescribed plateau.
Only the numerical pairings or admissible difference steps can
depend on the member: the coordinate window and cutoff are fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_actual_rectangular_second_representatives_on_fixed_plateau
    (A : P→O) (χ : P→ℝ) (hχ : ContDiff ℝ 1 χ) (f : P→W)
    {U S : Set P} (hU : IsOpen U) (hCv : Convex ℝ U) (hf : ContDiffOn ℝ 1 f U)
    {K N : NNReal} (hA : LipschitzOnWith K A U) (hN : ∀ z∈U,‖fderiv ℝ f z‖≤(N:ℝ))
    (hCR : ∀ z∈U,fderiv ℝ f z domainT=A z (fderiv ℝ f z domainS))
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (hSupp : tsupport χ⊆Ioo a b×ˢIoo c d) (hS : S⊆Ioo a b×ˢIoo c d)
    (hOne : EqOn χ (fun _=>(1:ℝ)) S) :
    ∀ e : P,∃ E≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ w : P,(w=domainS∨w=domainT)→
      NativeHoferCRActualTestLpTwoRepresentative f ℓ e w S a b c d E := by
  intro e
  have hE := actual_native_hofer_CR_uniform_difference_cutoff_energy A χ f hU hCv hχ hf
    hA N.2 hN hCR a b c d hRect hSupp hNear e
  obtain ⟨E,hE₀,hB⟩ := actual_native_hofer_CR_second_distribution_pairing_L2_of_uniform_energy A χ
    hχ.continuous f hU hCv hf N.2 hN a b c d hab hcd hRect e hE
  refine ⟨E,hE₀,?_⟩
  intro ℓ hℓ w hw
  have hExt := actual_native_hofer_CR_second_pairing_extends_on_real_Lp_two f hU hf
    a b c d hRect hS ℓ e w hE₀ (fun φ hφ hφS=>hB ℓ hℓ w hw φ hφ (hφS.trans hS)
      (fun z hz=>hOne (hφS hz)))
  exact actual_native_hofer_CR_Lp_two_representative_of_extension f ℓ e w a b c d hS E hExt

theorem native_hofer_CR_fixed_window_constructs_true_vector_weak_Hessian
    (p : P) (R ε b : ℝ) (hb : b<R)
    (A : P→O) (f : P→W) (hf : ContDiffOn ℝ 1 f (ball p R))
    (K N : NNReal) (hA : LipschitzOnWith K A (ball p R))
    (hGrad : ∀ z∈ball p R,‖fderiv ℝ f z‖≤(N:ℝ))
    (hNear : ∀ z∈ball p R,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (hCR : ∀ z∈ball p R,fderiv ℝ f z domainT=A z (fderiv ℝ f z domainS))
    (χ : P→ℝ) (m s t : NNReal) (hχ : NativeHoferCRSharedCutoff p ε b χ m s t) :
    NativeHoferCRExplicitVectorWeakTwo (Measure.restrict ν (ball p ε)) f (ball p ε) := by
  let x := p.1-b
  let y := p.1+b
  let c := p.2-b
  let d := p.2+b
  have hb₀ : 0<b := hχ.radius_pos.trans hχ.buffered
  have hxy : x≤y := by dsimp [x,y]; linarith
  have hcd : c≤d := by dsimp [c,d]; linarith
  have hRect : nativeHoferCRClosedRectangle x y c d=closedBall p b := by
    change Icc (p.1-b) (p.1+b)×ˢIcc (p.2-b) (p.2+b)=closedBall p b
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hOpen : Ioo x y×ˢIoo c d=ball p b := by
    change Ioo (p.1-b) (p.1+b)×ˢIoo (p.2-b) (p.2+b)=ball p b
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hRect' : nativeHoferCRClosedRectangle x y c d⊆ball p R := hRect.symm ▸ closedBall_subset_ball hb
  have hSupp : tsupport χ⊆Ioo x y×ˢIoo c d := hOpen.symm ▸ hχ.support
  have hS : ball p ε⊆Ioo x y×ˢIoo c d := by rw [hOpen]; exact ball_subset_ball hχ.buffered.le
  have hSc := native_hofer_CR_actual_rectangular_second_representatives_on_fixed_plateau A χ hχ.smooth f
    isOpen_ball (convex_ball p R) hf hA hGrad hCR x y c d hxy hcd hRect'
    (fun z hz=>hNear z (hRect' hz)) hSupp hS hχ.plateau
  have h := actual_native_hofer_CR_explicit_vector_weak_two_on_rectangle f
    isOpen_ball hf x y c d hxy hcd hRect' hS hSc
  have hSR : ball p ε⊆nativeHoferCRTestRectangle x y c d :=
    hS.trans (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  exact native_hofer_CR_explicit_weak_two_restrict_to_test_domain ν f hSR h

#print axioms native_hofer_CR_actual_rectangular_second_representatives_on_fixed_plateau
#print axioms native_hofer_CR_fixed_window_constructs_true_vector_weak_Hessian
end CannasHarness.Smooth.Ch11HoferNativeBoundary

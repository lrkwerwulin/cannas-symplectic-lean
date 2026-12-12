import CannasHarness.Chapter11HoferNativeCRDifferenceDistributionLimit

/-! The literal second distribution pairing, not an asserted L²
representative. The proof uses the genuine finite quotient,
Fubini/IBP at C¹, scalar square pairing, and the actual first
derivative limit. On the true unit cutoff region the test pairs
with the uncut derivative of the original reflected solution. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

/-- Distributional directional derivative of the actual continuous
first derivative: this is the test pairing, not a function representing it. -/
def nativeHoferCRSecondDistributionPairing
    (f : P→W) (ℓ : W→L[ℝ]ℝ) (e v : P) (φ : P→ℝ) (a b c d : ℝ) : ℝ :=
  -(∫ z,ℓ (fderiv ℝ f z e)*fderiv ℝ φ z v ∂nativeHoferCRRectMeasure a b c d)

/-- One L² constant for all real contractive projections, both source
partial directions, and all C¹ tests supported in the unit-cutoff region. -/
def NativeHoferCRBoundedSecondDistributionPairing
    (f : P→W) (χ : P→ℝ) (e : P) (a b c d : ℝ) : Prop :=
  ∃ A≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ v : P,(v=domainS∨v=domainT)→
    ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆Ioo a b×ˢIoo c d→
      (∀ z∈tsupport φ,χ z=1)→
      ‖nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d‖≤
        A*Real.sqrt (∫ z,φ z^2 ∂nativeHoferCRRectMeasure a b c d)

theorem actual_native_hofer_CR_second_distribution_pairing_L2_of_uniform_energy
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (hχ : Continuous χ) (f : P→W)
    {U : Set P} (hU : IsOpen U) (hCv : Convex ℝ U)
    (hf : ContDiffOn ℝ 1 f U) {M : ℝ} (hM : 0≤M) (hD : ∀ z∈U,‖fderiv ℝ f z‖≤M)
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (e : P) (hE : NativeHoferCRUniformDifferenceCutoffEnergy C χ f e a b c d) :
    NativeHoferCRBoundedSecondDistributionPairing f χ e a b c d := by
  let R := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  have hK : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨η,hη,hPad⟩ := hK.exists_thickening_subset_open hU hRect
  obtain ⟨B,_hB,δ,hδ,hEnergy⟩ := hE
  let H := 16*B^2*μ.real univ
  have hH : 0≤H := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) ENNReal.toReal_nonneg
  let σ := min η δ
  let ε := σ/(1+‖e‖)
  have hDen : 0<1+‖e‖ := by linarith [norm_nonneg e]
  have hε : 0<ε := div_pos (lt_min hη hδ) hDen
  let h := nativeHoferCRPositiveStep ε
  have hStep (n : ℕ) : 0<h n ∧ h n<ε := native_hofer_CR_positive_step_lt hε n
  have hNe (n : ℕ) : h n≠0 := ne_of_gt (hStep n).1
  have hT : Tendsto h atTop (𝓝 0) := native_hofer_CR_positive_step_tendsto_zero ε
  have hShift (n : ℕ) : ‖h n • e‖<σ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hStep n).1]
    calc
      _≤h n*(1+‖e‖) := mul_le_mul_of_nonneg_left (by linarith) (hStep n).1.le
      _<σ := (lt_div_iff₀ hDen).mp (hStep n).2
  have hPair (n : ℕ) : R⊆nativeHoferCRShiftPairDomain U e (h n) := by
    intro z hz
    refine ⟨hRect hz,hPad (mem_thickening_iff.mpr ⟨z,hz,?_⟩)⟩
    rw [dist_eq_norm,show z+h n • e-z=h n • e by abel]
    exact (hShift n).trans_le (min_le_left _ _)
  refine ⟨Real.sqrt H,Real.sqrt_nonneg _,?_⟩
  intro ℓ hℓ v hv φ hφ hSupp hOne
  let w (n : ℕ) (z : P) := χ z • nativeHoferCRVectorDifference f e (h n) z
  let u (n : ℕ) (z : P) := ℓ (w n z)
  let g (z : P) := fderiv ℝ φ z v
  let J (n : ℕ) := -(∫ z,u n z*g z ∂μ)
  let Y := nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d
  let V := ∫ z,φ z^2 ∂μ
  have hV : 0≤V := integral_nonneg (fun _=>sq_nonneg _)
  have hJ : Tendsto J atTop (𝓝 Y) := by
    have hG : Continuous g := native_hofer_CR_C1_partial_continuous φ hφ v
    have ht := native_hofer_CR_scalar_cutoff_difference_pairing_tendsto χ hχ f hU hCv hf hM hD
      a b c d hRect ℓ e g hG.continuousOn h hT hNe hPair
    have hEq : (fun z=>ℓ (χ z • fderiv ℝ f z e)*g z)=fun z=>ℓ (fderiv ℝ f z e)*g z := by
      funext z
      by_cases hz : z∈tsupport φ
      · rw [hOne z hz,one_smul]
      · simp only [g,fderiv_of_notMem_tsupport ℝ hz,zero_apply,mul_zero]
    rw [hEq] at ht
    exact ht.neg
  have hJb (n : ℕ) : (J n)^2≤H*V := by
    have he := hEnergy (h n) (hNe n) ((hShift n).trans_le (min_le_right _ _))
    have hw : ContDiff ℝ 1 (w n) := he.1
    have hu : ContDiff ℝ 1 (u n) := ℓ.contDiff.comp hw
    have hB : nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare (w n))≤H :=
      he.2.2.2
    have hb : (J n)=(∫ z,fderiv ℝ (u n) z v*φ z ∂μ) :=
      native_hofer_CR_C1_rectangle_integrate_by_parts (u n) φ hu hφ a b c d hab hcd hSupp v hv
    rw [hb]
    have hD1 := native_hofer_CR_C1_partial_continuous (u n) hu v
    have hC := native_hofer_CR_rectangle_scalar_integral_mul_sq_le
      (fun z=>fderiv ℝ (u n) z v) φ a b c d hD1.continuousOn hφ.continuous.continuousOn
    have hDom := (native_hofer_CR_component_partial_energy_le (w n) hw ℓ hℓ v hv a b c d).trans hB
    exact hC.trans (mul_le_mul_of_nonneg_right hDom hV)
  have hy : Y^2≤H*V := le_of_tendsto' (hJ.pow 2) hJb
  have hs : (‖Y‖)^2≤(Real.sqrt H*Real.sqrt V)^2 := by
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hH,Real.sq_sqrt hV]
    exact hy
  exact (sq_le_sq₀ (norm_nonneg Y) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hs

theorem actual_native_hofer_reflected_CR_second_distribution_pairing_L2_near_axis
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    ∃ ρ>0,ball p ρ⊆U ∧
      ∀ (a b c d : ℝ),a≤b→c≤d→nativeHoferCRClosedRectangle a b c d⊆ball p ρ→
        ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
          ∀ e : P,NativeHoferCRBoundedSecondDistributionPairing f χ e a b c d := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  obtain ⟨η,hη,hBall,hEnergy⟩ :=
    actual_native_hofer_reflected_CR_vector_difference_uniform_energy_near_axis C v hU hC
      hStd hTrace hF hIm hCR p hp hp₀
  let ρ := η/2
  have hρ : 0<ρ := half_pos hη
  have hρ' : ρ<η := half_lt_self hη
  have hClosed : closedBall p ρ⊆U := by
    intro z hz
    exact hBall (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hρ'))
  have hOpen : ball p ρ⊆U := ball_subset_closedBall.trans hClosed
  have hD : ContinuousOn (fderiv ℝ f) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨m,hm⟩ := (isCompact_closedBall p ρ).bddAbove_image ((hD.mono hClosed).norm)
  let M := max m 0
  have hM : 0≤M := le_max_right _ _
  have hDB (z : P) (hz : z∈ball p ρ) : ‖fderiv ℝ f z‖≤M :=
    (hm (mem_image_of_mem _ (ball_subset_closedBall hz))).trans (le_max_left _ _)
  refine ⟨ρ,hρ,hOpen,?_⟩
  intro a b c d hab hcd hRect χ hχ hS e
  have hE : NativeHoferCRUniformDifferenceCutoffEnergy A χ f e a b c d :=
    hEnergy a b c d (hRect.trans (ball_subset_ball hρ'.le)) χ hχ hS e
  exact actual_native_hofer_CR_second_distribution_pairing_L2_of_uniform_energy A χ hχ.continuous
    f isOpen_ball (convex_ball p ρ) (hF.mono hOpen) hM hDB a b c d hab hcd hRect e hE
#print axioms actual_native_hofer_CR_second_distribution_pairing_L2_of_uniform_energy
#print axioms actual_native_hofer_reflected_CR_second_distribution_pairing_L2_near_axis
end CannasHarness.Smooth.Ch11HoferNativeBoundary

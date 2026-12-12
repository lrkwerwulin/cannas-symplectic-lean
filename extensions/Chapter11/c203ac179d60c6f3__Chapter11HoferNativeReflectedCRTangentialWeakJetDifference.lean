import CannasHarness.Chapter11HoferNativeCRWeakJetDifferenceEquation

/-! Actual tangential increments of the reflected first jets.
A data-only bound is provided at each nonzero step, with its
explicit inverse-step loss. Uniform source control is not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18300000
set_option synthInstance.maxHeartbeats 1010000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_finite_difference_square_data_bound
    {S T : Set P} (e : P) (h : ℝ) (hST : S⊆T) (hST' : (fun z : P=>z+h • e) '' S⊆T)
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν T)) :
    (∫ z in S,‖nativeHoferCRVectorDifference q e h z‖^2 ∂ν)≤
      4*‖h⁻¹‖^2*(∫ y in T,‖q y‖^2 ∂ν) := by
  let μ := Measure.restrict ν S
  let q₁ := fun z=>q (z+h • e)
  have hM := Measure.restrict_mono_set ν hST
  have hQ : MemLp q 2 μ := hq.mono_measure hM
  obtain ⟨hS,hSh⟩ := native_hofer_CR_shift_actual_memLp_two_and_square_bound (h • e) hST' q hq
  have hQsq := MemLp.integrable_norm_pow (p:=2) hQ (by decide)
  have hSsq := MemLp.integrable_norm_pow (p:=2) hS (by decide)
  have hQb : (∫ z,‖q z‖^2 ∂μ)≤∫ y in T,‖q y‖^2 ∂ν :=
    integral_mono_measure hM (ae_of_all _ (fun _=>sq_nonneg _)) (MemLp.integrable_norm_pow (p:=2) hq (by decide))
  have hD : MemLp (q₁-q) 2 μ := hS.sub hQ
  have hi : (∫ z,‖q₁ z-q z‖^2 ∂μ)≤4*(∫ y in T,‖q y‖^2 ∂ν) := by
    calc
      _≤∫ z,(2:ℝ)*‖q₁ z‖^2+2*‖q z‖^2 ∂μ := by
        apply integral_mono (MemLp.integrable_norm_pow (p:=2) hD (by decide))
          ((hSsq.const_mul 2).add (hQsq.const_mul 2))
        intro z
        have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (q₁ z) (q z)) 2
        change ‖q₁ z-q z‖^2≤2*‖q₁ z‖^2+2*‖q z‖^2
        nlinarith [sq_nonneg (‖q₁ z‖-‖q z‖)]
      _≤_ := by
        rw [integral_add (hSsq.const_mul 2) (hQsq.const_mul 2),integral_const_mul,integral_const_mul]
        have hs' : (∫ z,‖q₁ z‖^2 ∂μ)≤∫ y in T,‖q y‖^2 ∂ν := hSh
        linarith
  unfold nativeHoferCRVectorDifference
  simp_rw [norm_smul,mul_pow]
  rw [integral_const_mul]
  change ‖h⁻¹‖^2*(∫ z,‖q₁ z-q z‖^2 ∂μ)≤_
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)

theorem actual_native_hofer_reflected_weak_jet_tangential_difference_window
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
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
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let Q := nativeHoferCRWeakFirst f
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal),
      LipschitzOnWith K A (ball p ε) ∧
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
      ∀ h : ℝ,h≠0→|h|<ε/2→∀ i,
        NativeHoferCRWeakDifferenceEquation p ε (ε/2) A (Q i) (H i 0) (H i 1) (F i) K domainT h ∧
        (∫ z in ball p (ε/2),‖nativeHoferCRWeakDifferenceSource A (F i) (H i 0) domainT h z‖^2 ∂ν)≤
          8*‖h⁻¹‖^2*(∫ y in ball p ε,‖F i y‖^2 ∂ν)+2*(K:ℝ)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂ν) := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε₀,hε₀,hBU,H,hQ₀,hH₀,hF₀,hT₀,hAE₀⟩ :=
    actual_native_hofer_reflected_CR_same_ball_L2_residual_ae C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hL := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨σ,hσ,K,_hUσ,hLip,_hJets⟩ := hL.commonLocalBound p hp
  let ε := min ε₀ σ
  have hε : 0<ε := lt_min hε₀ hσ
  have hsub : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hσsub : ball p ε⊆ball p σ := ball_subset_ball (min_le_right ..)
  have hl : LipschitzOnWith K A (ball p ε) := hLip.mono hσsub
  let μ := Measure.restrict ν (ball p ε)
  have hm := Measure.restrict_mono_set ν hsub
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ := (hQ₀ i).mono_measure hm
  have hH (i j : Fin 2) : MemLp (H i j) 2 μ := (hH₀ i j).mono_measure hm
  have hLF (i : Fin 2) : MemLp (F i) 2 μ := (hF₀ i).mono_measure hm
  have hT (i j : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hsub (Q i) (H i j) φ _ hs
      (hT₀ i j φ hc (hs.trans hsub))
  have hAE (i : Fin 2) : ∀ᵐ z ∂μ,H i 1 z-A z (H i 0 z)=F i z :=
    ((hAE₀.filter_mono (ae_mono hm)).mono (fun _ hz=>hz.2.2 i))
  refine ⟨ε,hε,hsub.trans hBU,H,K,hl,hH,hT,?_⟩
  intro h hh hsmall i
  have hShiftNorm : ‖h • domainT‖=|h| := by
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
  have hBuffer : ε/2+‖h • domainT‖<ε := by rw [hShiftNorm]; linarith
  have hx := native_hofer_CR_weak_actual_difference_equation p ε (ε/2) A hl (Q i) (H i 0)
    (H i 1) (F i) domainT h hh hBuffer (hQ i) (hH i 0) (hH i 1) (hLF i) (hT i 0) (hT i 1) (hAE i)
  refine ⟨hx,?_⟩
  obtain ⟨h0,h1⟩ := native_hofer_CR_fixed_inner_ball_shift_subset p (h • domainT) ε (ε/2) hBuffer
  have hb := native_hofer_CR_finite_difference_square_data_bound domainT h h0 h1 (F i) (hLF i)
  have hc := hx.source_square
  rw [native_hofer_CR_domain_basis_norm_one.2,mul_one] at hc
  linarith

#print axioms native_hofer_CR_finite_difference_square_data_bound
#print axioms actual_native_hofer_reflected_weak_jet_tangential_difference_window
end CannasHarness.Smooth.Ch11HoferNativeBoundary

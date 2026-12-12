import CannasHarness.Chapter11HoferNativeCRTangentialBranchSourceEnergy
import CannasHarness.Chapter11HoferNativeReflectedCRTrueTangentialJensen

/-! Uniform tangential forcing on one common ball for the actual
reflected CR first-jet difference system. Tangential displacements
preserve the closed-left versus open-right branch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRTangentialForcingBudget (p : P) (ε : ℝ) (M N L : NNReal)
    (H : Fin 2→Fin 2→P→W) (i : Fin 2) : ℝ :=
  3*(((L:ℝ)*(N:ℝ)^2)^2*Measure.real ν (ball p (ε/4))+
    ((M:ℝ)*(N:ℝ))^2*((∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν)+
      ∫ z in ball p (ε/2),‖H 0 1 z‖^2 ∂ν))

theorem actual_native_hofer_reflected_uniform_tangential_weak_jet_source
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
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K M N L : NNReal),
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
      ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
        NativeHoferCRWeakDifferenceEquation p ε (ε/4) A (Q i) (H i 0) (H i 1) (F i) K domainT h ∧
        (∫ z in ball p (ε/4),‖nativeHoferCRVectorDifference (Q i) domainT h z‖^2 ∂ν)≤
          (∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν) ∧
        (∫ z in ball p (ε/4),‖nativeHoferCRVectorDifference (F i) domainT h z‖^2 ∂ν)≤
          nativeHoferCRTangentialForcingBudget p ε M N L H i ∧
        (∫ z in ball p (ε/4),‖nativeHoferCRWeakDifferenceSource A (F i) (H i 0) domainT h z‖^2 ∂ν)≤
          2*nativeHoferCRTangentialForcingBudget p ε M N L H i+
            2*(K:ℝ)^2*(∫ z in ball p ε,‖H i 0 z‖^2 ∂ν) := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
    (nativeHoferCRWeakAxis i) z (Q 0 z)
  let B := nativeHoferCRTargetBranchJacobian C f
  have hC2 : ContDiffOn ℝ 2 C (ball (0:W) r) :=
    hC.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  obtain ⟨ε₀,hε₀,hTU,H,hQ₀,hH₀,hF₀,hTest₀,hAE₀⟩ :=
    actual_native_hofer_reflected_CR_same_ball_L2_residual_ae C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨ε₁,hε₁,K,_hTU₁,hLip,_hJ⟩ :=
    (actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm).commonLocalBound p hp
  obtain ⟨ε₂,hε₂,_hU₂,M,N,L,hB,hBL⟩ :=
    native_hofer_CR_actual_target_C2_spatial_branch_bounds C v hU r hC2 hF hIm p hp
  let ε := min ε₀ (min ε₁ ε₂)
  have hε : 0<ε := lt_min hε₀ (lt_min hε₁ hε₂)
  have hs₀ : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hs₁ : ball p ε⊆ball p ε₁ := ball_subset_ball ((min_le_right ..).trans (min_le_left ..))
  have hs₂ : ball p ε⊆ball p ε₂ := ball_subset_ball ((min_le_right ..).trans (min_le_right ..))
  have hsub := hs₀.trans hTU
  let μ := Measure.restrict ν (ball p ε)
  have hμ := Measure.restrict_mono_set ν hs₀
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ := (hQ₀ i).mono_measure hμ
  have hH (i j : Fin 2) : MemLp (H i j) 2 μ := (hH₀ i j).mono_measure hμ
  have hF' (i : Fin 2) : MemLp (F i) 2 μ := (hF₀ i).mono_measure hμ
  have hTest (i j : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hs₀ (Q i) (H i j) φ _ hs
      (hTest₀ i j φ hc (hs.trans hs₀))
  have hAE (i : Fin 2) : ∀ᵐ z ∂μ,H i 1 z-A z (H i 0 z)=F i z :=
    ((hAE₀.filter_mono (ae_mono hμ)).mono (fun _ hz=>hz.2.2 i))
  have hFr (i : Fin 2) (z : P) (hz : z∈ball p ε) : F i z=B z (Q i z) (Q 0 z) := by
    have hdz : DifferentiableAt ℝ f z :=
      ((hF z (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt one_ne_zero
    exact native_hofer_CR_actual_weak_source_branch_chain C v r hC2 z (hIm (hsub hz)) hdz i
  refine ⟨ε,hε,hsub,H,K,M,N,L,hH,hTest,?_⟩
  intro h hh hsmall i
  have hNorm : ‖h • domainT‖=|h| := by
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
  have hbuf : ε/4+‖h • domainT‖<ε := by rw [hNorm]; linarith
  let G (k : Fin 2) := native_hofer_CR_actual_first_jet_tangential_Jensen f H p ε hε
    hQ (fun j=>hH j 1) (fun j=>hTest j 1) h hh hsmall k
  have hSQ := native_hofer_CR_actual_tangential_force_square_estimate B (Q i) (Q 0) (F i) p (ε/4) ε M N L
    (hFr i) (fun z hz=>⟨(hB z (hs₂ hz)).1,(hB z (hs₂ hz)).2 i,(hB z (hs₂ hz)).2 0⟩)
    (fun x hx y hy=>hBL x (hs₂ hx) y (hs₂ hy)) h hh hbuf (hF' i) (G i).1 (G 0).1
  have hFB : (∫ z in ball p (ε/4),‖nativeHoferCRVectorDifference (F i) domainT h z‖^2 ∂ν)≤
      nativeHoferCRTangentialForcingBudget p ε M N L H i := by
    refine hSQ.trans ?_
    unfold nativeHoferCRTangentialForcingBudget
    gcongr
    · exact (G i).2
    · exact (G 0).2
  have hx := native_hofer_CR_weak_actual_difference_equation p ε (ε/4) A (hLip.mono hs₁) (Q i) (H i 0)
    (H i 1) (F i) domainT h hh hbuf (hQ i) (hH i 0) (hH i 1) (hF' i) (hTest i 0) (hTest i 1) (hAE i)
  refine ⟨hx,(G i).2,hFB,?_⟩
  have hS := hx.source_square
  rw [native_hofer_CR_domain_basis_norm_one.2,mul_one] at hS
  linarith

#print axioms actual_native_hofer_reflected_uniform_tangential_weak_jet_source
end CannasHarness.Smooth.Ch11HoferNativeBoundary

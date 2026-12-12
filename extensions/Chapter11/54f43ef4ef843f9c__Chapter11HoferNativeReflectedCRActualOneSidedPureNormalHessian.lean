import CannasHarness.Chapter11HoferNativeCRSameHessianAlignment
import CannasHarness.Chapter11HoferNativeCRGenuineSideInverseWeakProduct
import CannasHarness.Chapter11HoferNativeCRActualSideSquareNormalChain

/-! The usual reflected complex coefficient has a genuine inverse.
Each pure normal column of the same weak Hessian therefore has a
third weak derivative on each open side, with explicitly computed
coefficient and forcing. The statement does not paste the two sides. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_has_one_sided_pure_normal_weak_Hessian
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hSquare : ∀ y∈ball (0:W) r,∀ w,C y (C y w)=-w)
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let Q := nativeHoferCRWeakFirst f
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ γ>0,closedBall p γ⊆U ∧
      let μ := (ν).restrict (ball p γ)
      ∃ H G : Fin 2→Fin 2→P→W,
        (∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ᵐ z ∂μ,H 0 1 z=H 1 0 z ∧
          (∀ j,H 1 j z-A z (H 0 j z)=F j z) ∧ (∀ i,H i 1 z-A z (H i 0 z)=F i z)) ∧
        (∀ i,MemLp (G i 0) 2 μ ∧ ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
          NativeHoferCRWeakVectorTestIdentity μ (H i 1) (G i 0) φ domainS) ∧
        ∀ (b : Bool) (i : Fin 2),
          let S := nativeHoferCRLocalOpenSide p γ b
          let μs := (ν).restrict S
          let A' := nativeHoferCRActualSideCoefficient C f b
          let J := nativeHoferCRSideNormalForcing C f H b i
          let N := nativeHoferCRActualSidePureNormalJet C f H G F b i
          IsOpen S ∧ S.Nonempty ∧
            (∀ z∈S,A z=A' z ∧ ∀ w,A' z (A' z w)=-w) ∧
            MemLp (F i) 2 μs ∧ MemLp J 2 μs ∧ MemLp N 2 μs ∧
            (∀ᵐ z ∂μs,H i 0 z= -(A' z (H i 1 z-F i z))) ∧
            ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
              NativeHoferCRWeakVectorTestIdentity μs (F i) J φ domainS ∧
              NativeHoferCRWeakVectorTestIdentity μs (H i 0) N φ domainS := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
    (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε,hε,hEU,τ,hτ,hτε,H,G,_B,_hB,hH,hT,hG,hSide⟩ :=
    actual_native_hofer_reflected_has_one_sided_normal_weak_forcing C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨δ,hδ,_hDU,H',_hQ',hH',_hF',hT',hAE'⟩ :=
    actual_native_hofer_reflected_CR_same_ball_L2_residual_ae C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let γ := min τ δ
  have hγ : 0<γ := lt_min hτ hδ
  have hγτ : γ≤τ := min_le_left _ _
  have hγδ : γ≤δ := min_le_right _ _
  have hγε : γ<ε := hγτ.trans_lt (hτε.trans (by linarith))
  have hCE : closedBall p γ⊆ball p ε := closedBall_subset_ball hγε
  have hCU := hCE.trans hEU
  have hE := ball_subset_closedBall.trans hCE
  have hR := ball_subset_ball (x:=p) hγτ
  let μ := (ν).restrict (ball p γ)
  have hAE := native_hofer_CR_keep_original_Hessian_and_align_linearized_system p γ ε δ hγε.le hγδ
    Q F A H H' hH hH' hT hT' hAE'
  have hHγ (i j : Fin 2) : MemLp (H i j) 2 μ :=
    (hH i j).mono_measure (Measure.restrict_mono_set ν hE)
  have hGγ (i : Fin 2) : MemLp (G i 0) 2 μ :=
    (hG i).1.mono_measure (Measure.restrict_mono_set ν hR)
  have hTG (i : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p γ) :
      NativeHoferCRWeakVectorTestIdentity μ (H i 1) (G i 0) φ domainS :=
    native_hofer_CR_weak_test_nested_restriction ν hR (H i 1) (G i 0) φ domainS hS
      ((hG i).2.2 φ hφ (hS.trans hR))
  have hC₂ : ContDiffOn ℝ 2 C (ball (0:W) r) :=
    hC.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  refine ⟨γ,hγ,hCU,H,G,hHγ,?_,hAE,fun i=>⟨hGγ i,hTG i⟩,?_⟩
  · intro i j φ hφ hS
    exact native_hofer_CR_weak_test_nested_restriction ν hE (Q i) (H i j) φ _ hS
      (hT i j φ hφ (hS.trans hE))
  · intro b i
    let S := nativeHoferCRLocalOpenSide p γ b
    let S₀ := nativeHoferCRLocalOpenSide p τ b
    let μs := (ν).restrict S
    let A' := nativeHoferCRActualSideCoefficient C f b
    let D := fun z=>nativeHoferCRSideJacobian C f b z (Q 0 z)
    let J := nativeHoferCRSideNormalForcing C f H b i
    let N := nativeHoferCRActualSidePureNormalJet C f H G F b i
    have hS : S⊆ball p γ := inter_subset_left
    have hS₀ : S⊆S₀ := fun _ hz=>⟨hR hz.1,hz.2⟩
    have hM := Measure.restrict_mono_set ν hS
    have hM₀ := Measure.restrict_mono_set ν hS₀
    obtain ⟨_hO₀,_hN₀,hFL,hJL,hJF⟩ := hSide b i
    have hO := native_hofer_CR_open_sided_ball_isOpen p γ b
    have hN := native_hofer_CR_open_sided_ball_nonempty p hp₀ γ hγ b
    obtain ⟨hA',hAg,hSq,hD⟩ :=
      native_hofer_CR_exact_reflected_side_C1_square_chain C v hU r b hC₂ hSquare hTrace hF hIm
        p γ (hE.trans hEU)
    have hFS : MemLp (F i) 2 μs := hFL.mono_measure hM₀
    have hJS : MemLp J 2 μs := hJL.mono_measure hM₀
    have hTF (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hK : tsupport φ⊆S) :
        NativeHoferCRWeakVectorTestIdentity μs (F i) J φ domainS :=
      native_hofer_CR_weak_test_nested_restriction ν hS₀ (F i) J φ domainS hK (hJF φ hφ (hK.trans hS₀))
    have hTS (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hK : tsupport φ⊆S) :
        NativeHoferCRWeakVectorTestIdentity μs (H i 1) (G i 0) φ domainS :=
      native_hofer_CR_weak_test_nested_restriction ν hS (H i 1) (G i 0) φ domainS hK (hTG i φ hφ (hK.trans hS))
    have hAES : ∀ᵐ z ∂μs,H i 1 z-A' z (H i 0 z)=F i z := by
      filter_upwards [ae_mono hM hAE,ae_restrict_mem (μ:=ν) hO.measurableSet] with z hz hzS
      have hh : A z=A' z := hAg z hzS
      rw [←hh]
      exact hz.2.2 i
    have hInverse : ∀ᵐ z ∂μs,H i 0 z= -(A' z (H i 1 z-F i z)) := by
      filter_upwards [hAES,ae_restrict_mem (μ:=ν) hO.measurableSet] with z hz hzS
      have he : H i 1 z-F i z=A' z (H i 0 z) :=
        sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hz).trans (add_comm _ _))
      rw [he,hSq z hzS,neg_neg]
    have hW : MemLp N 2 μs ∧ ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
        NativeHoferCRWeakVectorTestIdentity μs (H i 0) N φ domainS :=
      native_hofer_CR_tested_inverse_normal_on_real_open_side p γ b hU hCU A' D hA'
        (fun z hz=>(hD z hz).symm) (H i 0) (H i 1) (F i) (G i 0) J hSq hAES
        ((hHγ i 1).mono_measure hM) hFS ((hGγ i).mono_measure hM) hJS hTS hTF
    exact ⟨hO,hN,fun z hz=>⟨hAg z hz,hSq z hz⟩,hFS,hJS,hW.1,hInverse,
      fun φ hφ hz=>⟨hTF φ hφ hz,hW.2 φ hφ hz⟩⟩

#print axioms actual_native_hofer_reflected_has_one_sided_pure_normal_weak_Hessian
end CannasHarness.Smooth.Ch11HoferNativeBoundary

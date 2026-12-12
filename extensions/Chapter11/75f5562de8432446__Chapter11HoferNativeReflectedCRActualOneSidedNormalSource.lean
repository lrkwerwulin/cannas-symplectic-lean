import CannasHarness.Chapter11HoferNativeCRActualOneSidedSourceGeometry
import CannasHarness.Chapter11HoferNativeCRBilinearWeakSourceNormal

/-! The original reflected forcing has an actual one-sided normal
weak derivative. Its three terms retain the same f, Q, H and D²
of the actual target branch. These identities are not pasted at the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26500000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_has_one_sided_normal_weak_forcing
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
    let Q := nativeHoferCRWeakFirst f
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧
      ∃ (H G : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧ (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ i,MemLp (G i 0) 2 (Measure.restrict ν (ball p γ)) ∧ (∫ z in ball p γ,‖G i 0 z‖^2 ∂ν)≤4*B i ∧
          ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
            NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H i 1) (G i 0) φ domainS) ∧
        ∀ (b : Bool) (i : Fin 2),
          let S := nativeHoferCRLocalOpenSide p γ b
          let μ := Measure.restrict ν S
          let J := nativeHoferCRSideNormalForcing C f H b i
          IsOpen S ∧ S.Nonempty ∧ MemLp (F i) 2 μ ∧ MemLp J 2 μ ∧
            ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ (F i) J φ domainS := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
    (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε,hε,hBU,γ,hγ,hγε,H,G,B,hB,hH,hTest,_hD,hG,hNormal⟩ :=
    actual_native_hofer_reflected_has_mixed_normal_third_weak_derivatives C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let δ := ε/2
  have hγδ : γ<δ := by dsimp [δ]; linarith
  have hCU : closedBall p δ⊆U := (closedBall_subset_ball (half_lt_self hε)).trans hBU
  have hGU : closedBall p γ⊆U := (closedBall_subset_closedBall hγδ.le).trans hCU
  have hSub : ball p δ⊆ball p ε := ball_subset_ball (half_lt_self hε).le
  have hμδ := Measure.restrict_mono_set ν hSub
  have hQC (i : Fin 2) : ContinuousOn (Q i) (closedBall p δ) :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hCU).clm_apply continuousOn_const
  have hH' (i j : Fin 2) : MemLp (H i j) 2 (Measure.restrict ν (ball p δ)) := (hH i j).mono_measure hμδ
  have hTest' (i j : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p δ) :
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p δ)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hSub (Q i) (H i j) φ _ hs
      (hTest i j φ hc (hs.trans hSub))
  have hC₂ : ContDiffOn ℝ 2 C (ball (0:W) r) :=
    hC.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  refine ⟨ε,hε,hBU,γ,hγ,hγε,H,G,B,hB,hH,hTest,
    fun i=>⟨(hG i 0).1,(hG i 0).2.1,hNormal i⟩,?_⟩
  intro b i
  let C' := nativeHoferCRTargetSide C b
  let A := nativeHoferCRSideJacobian C f b
  let S := nativeHoferCRLocalOpenSide p γ b
  let μ := Measure.restrict ν S
  let J := nativeHoferCRSideNormalForcing C f H b i
  let U₀ := nativeHoferCRBilinearSourceValue A (Q i) (Q 0)
  let U₁ := nativeHoferCRBilinearSourceDerivative A (fun z=>fderiv ℝ A z domainS)
    (Q i) (Q 0) (H i 0) (H 0 0)
  have hA : ContDiffOn ℝ 1 A U :=
    ((native_hofer_CR_target_side_C2 C r b hC₂).fderiv_of_isOpen isOpen_ball (by norm_num)).comp hF hIm
  obtain ⟨hU₀,hU₁,hWeak⟩ :=
    native_hofer_CR_actual_bilinear_source_weak_normal_product p δ γ hγ hγδ A hU hA hGU
      (Q i) (Q 0) (hQC i) (hQC 0) (H i) (H 0) (hH' i) (hH' 0) (hTest' i) (hTest' 0)
  have hSO : IsOpen S := native_hofer_CR_open_sided_ball_isOpen p γ b
  have hSN : S.Nonempty := native_hofer_CR_open_sided_ball_nonempty p hp₀ γ hγ b
  have hS : S⊆ball p γ := inter_subset_left
  have hμ := Measure.restrict_mono_set ν hS
  have hFz (z : P) (hz : z∈S) : DifferentiableAt ℝ f z :=
    let hzU := hGU (ball_subset_closedBall (hS hz))
    ((hF z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hImz (z : P) (hz : z∈S) : f z∈ball (0:W) r := hIm (hGU (ball_subset_closedBall (hS hz)))
  have he₀ : U₀=ᵐ[μ]F i := by
    filter_upwards [ae_restrict_mem (μ:=ν) hSO.measurableSet] with z hz
    exact (native_hofer_CR_actual_one_sided_source_value C v r p γ b hC₂ z hz (hImz z hz) (hFz z hz) i).symm
  have he₁ : U₁=ᵐ[μ]J := by
    filter_upwards [ae_restrict_mem (μ:=ν) hSO.measurableSet] with z hz
    have hh := native_hofer_CR_actual_side_jacobian_normal_chain C f r b hC₂ z (hImz z hz) (hFz z hz)
    change fderiv ℝ A z domainS= fderiv ℝ (fderiv ℝ C') (f z) (Q 0 z) at hh
    exact congrArg (fun dA : D=>dA (Q i z) (Q 0 z)+A z (H i 0 z) (Q 0 z)+A z (Q i z) (H 0 0 z)) hh
  refine ⟨hSO,hSN,(memLp_congr_ae he₀).mp (hU₀.mono_measure hμ),
    (memLp_congr_ae he₁).mp (hU₁.mono_measure hμ),?_⟩
  intro φ hc hs
  have hh := native_hofer_CR_weak_test_nested_restriction ν hS U₀ U₁ φ domainS hs
    (hWeak φ hc (hs.trans hS))
  have hl : (fun z=>φ z • U₁ z)=ᵐ[μ]fun z=>φ z • J z :=
    he₁.mono (fun z hz=>congrArg (fun w : W=>φ z • w) hz)
  have hr' : (fun z=>fderiv ℝ φ z domainS • U₀ z)=ᵐ[μ]fun z=>fderiv ℝ φ z domainS • F i z :=
    he₀.mono (fun z hz=>congrArg (fun w : W=>fderiv ℝ φ z domainS • w) hz)
  exact ⟨hh.1.congr hl,hh.2.1.congr hr',
    (integral_congr_ae hl).symm.trans (hh.2.2.trans (congrArg Neg.neg (integral_congr_ae hr')))⟩

#print axioms actual_native_hofer_reflected_has_one_sided_normal_weak_forcing
end CannasHarness.Smooth.Ch11HoferNativeBoundary

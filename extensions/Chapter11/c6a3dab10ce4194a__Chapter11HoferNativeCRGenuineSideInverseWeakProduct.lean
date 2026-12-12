import CannasHarness.Chapter11HoferNativeReflectedCRActualOneSidedNormalSource

/-! An exact C¹ multiplier on either actual open side. It acts on
true L² distributions; no continuity of the differentiated field,
zero-extension derivative or boundary test is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem weak_vectors_subtract
    (μ : Measure P) (q h g k : P→W) (φ : P→ℝ) (e : P)
    (h₁ : NativeHoferCRWeakVectorTestIdentity μ q h φ e)
    (h₂ : NativeHoferCRWeakVectorTestIdentity μ g k φ e) :
    NativeHoferCRWeakVectorTestIdentity μ (fun z=>q z-g z) (fun z=>h z-k z) φ e := by
  have eL : (fun z=>φ z • (h z-k z))=(fun z=>φ z • h z)-(fun z=>φ z • k z) := by
    funext z
    exact smul_sub _ _ _
  have eR : (fun z=>fderiv ℝ φ z e • (q z-g z))=
      (fun z=>fderiv ℝ φ z e • q z)-(fun z=>fderiv ℝ φ z e • g z) := by
    funext z
    exact smul_sub _ _ _
  refine ⟨eL.symm ▸ h₁.1.sub h₂.1,eR.symm ▸ h₁.2.1.sub h₂.2.1,?_⟩
  rw [eL,eR]
  change (∫ z,φ z • h z-φ z • k z ∂μ)=
    -(∫ z,fderiv ℝ φ z e • q z-fderiv ℝ φ z e • g z ∂μ)
  rw [integral_sub h₁.1 h₂.1,integral_sub h₁.2.1 h₂.2.1,h₁.2.2,h₂.2.2]
  abel

private theorem weak_vectors_transport_ae
    (μ : Measure P) (q h g k : P→W) (φ : P→ℝ) (e : P)
    (hq : q=ᵐ[μ]g) (hh : h=ᵐ[μ]k)
    (h₁ : NativeHoferCRWeakVectorTestIdentity μ q h φ e) :
    NativeHoferCRWeakVectorTestIdentity μ g k φ e := by
  have hL : (fun z=>φ z • h z)=ᵐ[μ](fun z=>φ z • k z) :=
    hh.mono (fun z hz=>congrArg (fun w : W=>φ z • w) hz)
  have hR : (fun z=>fderiv ℝ φ z e • q z)=ᵐ[μ](fun z=>fderiv ℝ φ z e • g z) :=
    hq.mono (fun z hz=>congrArg (fun w : W=>fderiv ℝ φ z e • w) hz)
  exact ⟨h₁.1.congr hL,h₁.2.1.congr hR,
    (integral_congr_ae hL).symm.trans (h₁.2.2.trans (congrArg Neg.neg (integral_congr_ae hR)))⟩

theorem native_hofer_CR_tested_inverse_normal_on_real_open_side
    (p : P) (γ : ℝ) (b : Bool) {U : Set P} (hU : IsOpen U)
    (hC : closedBall p γ⊆U)
    (A D : P→O) (hA : ContDiffOn ℝ 1 A U)
    (hD : ∀ z∈nativeHoferCRLocalOpenSide p γ b,D z=fderiv ℝ A z domainS)
    (Hn Ht F G J : P→W) :
    let S := nativeHoferCRLocalOpenSide p γ b
    let μ := (ν).restrict S
    let N := fun z=> -(D z (Ht z-F z))-A z (G z-J z)
    (∀ z∈S,∀ w,A z (A z w)=-w)→
    (∀ᵐ z ∂μ,Ht z-A z (Hn z)=F z)→
    MemLp Ht 2 μ→MemLp F 2 μ→MemLp G 2 μ→MemLp J 2 μ→
    (∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ Ht G φ domainS)→
    (∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ F J φ domainS)→
    MemLp N 2 μ ∧ ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ Hn N φ domainS := by
  dsimp only
  intro hSq hEq hHt hF hG hJ hWT hWF
  let S := nativeHoferCRLocalOpenSide p γ b
  let μ := (ν).restrict S
  let q := fun z=>Ht z-F z
  let K := fun z=>G z-J z
  let B := fun z=> -A z
  let Δ := fun z=>fderiv ℝ A z domainS
  let N := fun z=> -(D z (q z))-A z (K z)
  have hS : S⊆ball p γ := inter_subset_left
  have hO : IsOpen S := native_hofer_CR_open_sided_ball_isOpen p γ b
  have hSC : S⊆closedBall p γ := hS.trans ball_subset_closedBall
  have hSU : S⊆U := hSC.trans hC
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hS).trans_lt (measure_ball_lt_top (μ:=ν))).ne
  have hq : MemLp q 2 μ := hHt.sub hF
  have hK : MemLp K 2 μ := hG.sub hJ
  have hAC := hA.continuousOn.mono hC
  have hDC : ContinuousOn Δ (closedBall p γ) :=
    ((hA.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hC
  obtain ⟨a,ha⟩ := (isCompact_closedBall p γ).exists_bound_of_continuousOn hAC
  obtain ⟨d,hd⟩ := (isCompact_closedBall p γ).exists_bound_of_continuousOn hDC
  have hDae : Δ=ᵐ[μ]D := by
    filter_upwards [ae_restrict_mem (μ:=ν) hO.measurableSet] with z hz
    exact (hD z hz).symm
  have hAD : MemLp (fun z=>A z (K z)) 2 μ :=
    native_hofer_CR_bounded_operator_memLp_two μ A K hK ((hAC.mono hSC).aestronglyMeasurable hO.measurableSet)
      a ((ae_restrict_mem (μ:=ν) hO.measurableSet).mono (fun z hz=>ha z (hSC hz)))
  have hDD : MemLp (fun z=>Δ z (q z)) 2 μ :=
    native_hofer_CR_bounded_operator_memLp_two μ Δ q hq ((hDC.mono hSC).aestronglyMeasurable hO.measurableSet)
      d ((ae_restrict_mem (μ:=ν) hO.measurableSet).mono (fun z hz=>hd z (hSC hz)))
  have heD : (fun z=>Δ z (q z))=ᵐ[μ]fun z=>D z (q z) :=
    hDae.mono (fun z hz=>congrArg (fun L : O=>L (q z)) hz)
  have hDN := (memLp_congr_ae heD).mp hDD
  have hN : MemLp N 2 μ := hDN.neg.sub hAD
  refine ⟨hN,?_⟩
  intro φ hφ hφS
  have hj := native_hofer_CR_smooth_operator_weak_product μ B q K hO (hA.neg.mono hSU)
    (hq.integrable (by norm_num)) (hK.integrable (by norm_num)) domainS
    (fun ψ hψ hψS=>weak_vectors_subtract μ Ht G F J ψ domainS (hWT ψ hψ hψS) (hWF ψ hψ hψS))
    φ hφ hφS ((isCompact_closedBall p γ).of_isClosed_subset (isClosed_tsupport φ) (hφS.trans hSC))
  have hInv : (fun z=>B z (q z))=ᵐ[μ]Hn := by
    filter_upwards [hEq,ae_restrict_mem (μ:=ν) hO.measurableSet] with z he hz
    have hh : q z=A z (Hn z) := by
      change Ht z-F z=A z (Hn z)
      exact (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _)))
    change -(A z (q z))=Hn z
    rw [hh,hSq z hz,neg_neg]
  have hDiff : (fun z=>B z (K z)+fderiv ℝ B z domainS (q z))=ᵐ[μ]N := by
    filter_upwards [ae_restrict_mem (μ:=ν) hO.measurableSet] with z hz
    have hdA : DifferentiableAt ℝ A z :=
      ((hA z (hSU hz)).contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt one_ne_zero
    have h' : fderiv ℝ B z= -(fderiv ℝ A z) := hdA.hasFDerivAt.neg.fderiv
    change -(A z (K z))+fderiv ℝ B z domainS (q z)= -(D z (q z))-A z (K z)
    rw [h',neg_apply,neg_apply,hD z hz]
    abel
  exact weak_vectors_transport_ae μ _ _ Hn N φ domainS hInv hDiff hj

#print axioms native_hofer_CR_tested_inverse_normal_on_real_open_side
end CannasHarness.Smooth.Ch11HoferNativeBoundary

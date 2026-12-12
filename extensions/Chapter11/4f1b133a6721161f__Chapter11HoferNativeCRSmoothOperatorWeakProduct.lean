import CannasHarness.Chapter11HoferNativeCRWeakMultiplierTests

/-! A genuine C¹ operator multiplies an L¹ vector weakly differentiable
in a fixed direction. The compact tests stay inside the original open
set; the weak vector input need not itself be smooth or continuous. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem integrable_weighted_matrix_entry
    (μ : Measure P) (χ : P→ℝ) (B : P→O) {U : Set P} (hU : IsOpen U)
    (hχ : Continuous χ) (hB : ContinuousOn B U) (hs : tsupport χ⊆U)
    (hc : HasCompactSupport χ) (w : W) (ℓ : W→L[ℝ]ℝ)
    (g : P→ℝ) (hg : Integrable g μ) :
    Integrable (fun z=>(χ z * ℓ (B z w)) * g z) μ := by
  obtain ⟨hC,K,_hK,hM⟩ := native_hofer_CR_weighted_operator_compact_bound χ B hU hχ hB hs hc
  have hC' : Continuous (fun z=>ℓ ((χ z • B z) w)) := ℓ.continuous.comp (hC.clm_apply continuous_const)
  have hI := hg.bdd_mul hC'.aestronglyMeasurable (c:=‖ℓ‖*(K*‖w‖)) (ae_of_all _ (fun z=>
    (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((χ z • B z).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)))
      (norm_nonneg _))))
  simpa only [smul_apply,map_smul,smul_eq_mul] using hI

theorem native_hofer_CR_smooth_operator_weak_product
    (μ : Measure P) (B : P→O) (q H : P→W) {U : Set P} (hU : IsOpen U)
    (hB : ContDiffOn ℝ 1 B U) (hq : Integrable q μ) (hH : Integrable H μ)
    (e : P) (hWeak : ∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆U→
      NativeHoferCRWeakVectorTestIdentity μ q H ψ e)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆U) (hK : HasCompactSupport φ) :
    NativeHoferCRWeakVectorTestIdentity μ (fun z=>B z (q z))
      (fun z=>B z (H z)+(fderiv ℝ B z e) (q z)) φ e := by
  let D := fun z=>fderiv ℝ B z e
  let dφ := fun z=>fderiv ℝ φ z e
  have hDf : ContinuousOn D U :=
    (hB.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdφ : Continuous dφ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdS : tsupport dφ⊆U := (tsupport_fderiv_apply_subset ℝ e).trans hS
  have hdK : HasCompactSupport dφ := hK.fderiv_apply ℝ e
  let F₁ := fun z=>φ z • B z (H z)
  let F₂ := fun z=>φ z • D z (q z)
  let F₃ := fun z=>dφ z • B z (q z)
  have h₁ : Integrable F₁ μ := native_hofer_CR_weighted_operator_integrable_apply μ φ B H hH hU
    hφ.continuous hB.continuousOn hS hK
  have h₂ : Integrable F₂ μ := native_hofer_CR_weighted_operator_integrable_apply μ φ D q hq hU
    hφ.continuous hDf hS hK
  have h₃ : Integrable F₃ μ := native_hofer_CR_weighted_operator_integrable_apply μ dφ B q hq hU
    hdφ hB.continuousOn hdS hdK
  change Integrable (fun z=>φ z • (B z (H z)+D z (q z))) μ ∧ Integrable F₃ μ ∧ _
  simp only [smul_add]
  refine ⟨h₁.add h₂,h₃,?_⟩
  change (∫ z,F₁ z+F₂ z ∂μ)=-(∫ z,F₃ z ∂μ)
  rw [integral_add h₁ h₂]
  apply native_hofer_CR_weak_target_projection_ext
  intro k
  let ℓ := nativeHoferCRWeakTargetCoordinate k
  let L := nativeHoferCRWeakTargetCoordinate
  let w := nativeHoferCRWeakTargetAxis
  change ℓ ((∫ z,F₁ z ∂μ)+(∫ z,F₂ z ∂μ))=ℓ (-(∫ z,F₃ z ∂μ))
  rw [map_add,map_neg,←ℓ.integral_comp_comm h₁,←ℓ.integral_comp_comm h₂,←ℓ.integral_comp_comm h₃]
  let b (j : Fin 4) := fun z=>ℓ (B z (w j))
  let db (j : Fin 4) := fun z=>ℓ (D z (w j))
  let u₁ (j : Fin 4) := fun z=>(φ z*b j z)*L j (H z)
  let u₂ (j : Fin 4) := fun z=>(φ z*db j z)*L j (q z)
  let u₃ (j : Fin 4) := fun z=>(dφ z*b j z)*L j (q z)
  have hi₁ (j : Fin 4) : Integrable (u₁ j) μ :=
    integrable_weighted_matrix_entry μ φ B hU hφ.continuous hB.continuousOn hS hK
      (w j) ℓ _ ((L j).integrable_comp hH)
  have hi₂ (j : Fin 4) : Integrable (u₂ j) μ :=
    integrable_weighted_matrix_entry μ φ D hU hφ.continuous hDf hS hK
      (w j) ℓ _ ((L j).integrable_comp hq)
  have hi₃ (j : Fin 4) : Integrable (u₃ j) μ :=
    integrable_weighted_matrix_entry μ dφ B hU hdφ hB.continuousOn hdS hdK
      (w j) ℓ _ ((L j).integrable_comp hq)
  have hSum (χ : P→ℝ) (A : P→O) (v : P→W) :
      (fun z=>ℓ (χ z • A z (v z)))=fun z=>∑ j : Fin 4,(χ z * ℓ (A z (w j)))*L j (v z) := by
    funext z
    rw [map_smul,smul_eq_mul,native_hofer_CR_weak_apply_matrix_entries,Finset.mul_sum]
    simp only [mul_assoc]
    rfl
  rw [show (fun z=>ℓ (F₁ z))=(fun z=>∑ j : Fin 4,u₁ j z) from hSum φ B H,
      show (fun z=>ℓ (F₂ z))=(fun z=>∑ j : Fin 4,u₂ j z) from hSum φ D q,
      show (fun z=>ℓ (F₃ z))=(fun z=>∑ j : Fin 4,u₃ j z) from hSum dφ B q]
  rw [integral_finsetSum Finset.univ (fun j _=>hi₁ j),
    integral_finsetSum Finset.univ (fun j _=>hi₂ j),
    integral_finsetSum Finset.univ (fun j _=>hi₃ j),←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let ψ := fun z=>φ z*b j z
  have hbj : ContDiffOn ℝ 1 (b j) U :=
    ℓ.contDiff.comp_contDiffOn (hB.clm_apply contDiffOn_const)
  obtain ⟨hψ,hψS⟩ := native_hofer_CR_scalar_product_test φ (b j) hU hφ hbj hS
  have hW := hWeak ψ hψ (hψS.trans hS)
  have hDiff (z : P) : fderiv ℝ ψ z e=dφ z*b j z+φ z*db j z := by
    by_cases hz : z∈U
    · have hBa : DifferentiableAt ℝ B z := ((hB z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have hEval := (hBa.hasFDerivAt.clm_apply (hasFDerivAt_const (w j) z))
      have hEval' : HasFDerivAt (b j) (ℓ.comp ((fderiv ℝ B z).flip (w j))) z := by
        change HasFDerivAt (fun y=>ℓ (B y (w j))) _ z
        simpa only [Function.comp_def,ContinuousLinearMap.comp_zero,zero_add] using ℓ.hasFDerivAt.comp z hEval
      have hh := (hφ.differentiable one_ne_zero z).hasFDerivAt.mul hEval'
      have hd : fderiv ℝ ψ z = _ := hh.fderiv
      rw [hd]
      change φ z*db j z+b j z*dφ z=_
      ring
    · have hS' : z∉tsupport φ := fun h=>hz (hS h)
      have hψS' : z∉tsupport ψ := fun h=>hS' (hψS h)
      simp only [fderiv_of_notMem_tsupport ℝ hψS',zero_apply,dφ,
        fderiv_of_notMem_tsupport ℝ hS',image_eq_zero_of_notMem_tsupport hS',zero_mul,add_zero]
  have hJ := congrArg (L j) hW.2.2
  rw [map_neg,←(L j).integral_comp_comm hW.1,←(L j).integral_comp_comm hW.2.1] at hJ
  simp only [map_smul,smul_eq_mul,hDiff,add_mul] at hJ
  change (∫ z,u₁ j z ∂μ)=-(∫ z,u₃ j z+u₂ j z ∂μ) at hJ
  rw [integral_add (hi₃ j) (hi₂ j)] at hJ
  linarith

/-- On the same actual local ball and the same product Lebesgue
measure, L² is sufficient for the genuine smooth-operator product. -/
theorem native_hofer_CR_smooth_operator_weak_product_on_ball
    (p : P) (ε : ℝ) (B : P→O) (q H : P→W) (e : P)
    (hB : ContDiffOn ℝ 1 B (ball p ε)) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp H 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q H ψ e)→
    ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (fun z=>B z (q z))
        (fun z=>B z (H z)+(fderiv ℝ B z e) (q z)) φ e := by
  dsimp only
  intro hq hH hWeak φ hφ hS
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  exact native_hofer_CR_smooth_operator_weak_product μ B q H isOpen_ball hB
    (hq.integrable (by norm_num)) (hH.integrable (by norm_num)) e hWeak φ hφ hS
    ((isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall))

#print axioms native_hofer_CR_smooth_operator_weak_product
#print axioms native_hofer_CR_smooth_operator_weak_product_on_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary

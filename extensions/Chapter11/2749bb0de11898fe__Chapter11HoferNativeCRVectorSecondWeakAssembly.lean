import CannasHarness.Chapter11HoferNativeCRWeakVectorCoordinates

/-! Four actual scalar representatives give one stock-product
vector representative of the second weak derivative for the fixed
two directions. Both test integrands really are integrable. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15400000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_vector_second_from_actual_scalar_representatives
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    (e v : P) (S : Set P) (A : ℝ)
    (hRep : ∀ k : Fin 4,NativeHoferCRActualTestLpTwoRepresentative
      f (nativeHoferCRWeakTargetCoordinate k) e v S a b c d A) :
    let μ := nativeHoferCRRectMeasure a b c d
    ∃ H : P→W,MemLp H 2 μ∧
      ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆S→
        Integrable (fun z=>φ z • H z) μ ∧
        Integrable (fun z=>fderiv ℝ φ z v • (fderiv ℝ f z e)) μ ∧
          (∫ z,φ z • H z ∂μ)=-(∫ z,fderiv ℝ φ z v • (fderiv ℝ f z e) ∂μ) := by
  let μ := nativeHoferCRRectMeasure a b c d
  have hAll (k : Fin 4) : ∃ g : NativeHoferCRRealLpTwo μ,‖g‖≤A∧
      ∀ φ : nativeHoferCRLocalScalarTests S,
        Integrable (fun z=>g z*(φ : P→ℝ) z) μ ∧
          (∫ z,g z*(φ : P→ℝ) z ∂μ)=
            nativeHoferCRSecondDistributionPairing f (nativeHoferCRWeakTargetCoordinate k) e v φ a b c d :=
    hRep k
  choose g _hg hVal using hAll
  let G (k : Fin 4) : P→ℝ := g k
  let H := nativeHoferCRWeakAssembledVector G
  refine ⟨H,native_hofer_CR_weak_assembled_memLp μ G (fun k=>Lp.memLp (g k)),?_⟩
  intro φ hφ hφS
  let x : nativeHoferCRLocalScalarTests S := ⟨φ,hφ,hφS⟩
  let L (z : P) := φ z • H z
  let D (z : P) := fderiv ℝ φ z v • (fderiv ℝ f z e)
  have hL : Integrable L μ := native_hofer_CR_weak_assembled_smul_integrable μ G φ (fun k=>(hVal k x).1)
  have hF : ContinuousOn (fun z=>fderiv ℝ f z e) (nativeHoferCRClosedRectangle a b c d) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR).clm_apply continuousOn_const
  have hD : Integrable D μ := native_hofer_CR_rectangle_vector_integrable a b c d D
    ((native_hofer_CR_C1_partial_continuous φ hφ v).continuousOn.smul hF)
  refine ⟨hL,hD,?_⟩
  apply native_hofer_CR_weak_target_projection_ext
  intro k
  let ℓ := nativeHoferCRWeakTargetCoordinate k
  change ℓ (∫ z,L z ∂μ)=ℓ (-(∫ z,D z ∂μ))
  rw [←ℓ.integral_comp_comm hL,map_neg,←ℓ.integral_comp_comm hD]
  have hEL : (fun z=>ℓ (L z))=fun z=>(g k) z*φ z := by
    funext z
    change ℓ (φ z • nativeHoferCRWeakAssembledVector G z)=G k z*φ z
    rw [map_smul,smul_eq_mul]
    change φ z*nativeHoferCRWeakTargetCoordinate k (nativeHoferCRWeakAssembledVector G z)=G k z*φ z
    rw [native_hofer_CR_weak_projection_assembled,mul_comm]
  have hED : (fun z=>ℓ (D z))=fun z=>ℓ (fderiv ℝ f z e)*fderiv ℝ φ z v := by
    funext z
    change ℓ (fderiv ℝ φ z v • (fderiv ℝ f z e))=_
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [hEL,hED]
  exact (hVal k x).2
#print axioms native_hofer_CR_vector_second_from_actual_scalar_representatives
end CannasHarness.Smooth.Ch11HoferNativeBoundary

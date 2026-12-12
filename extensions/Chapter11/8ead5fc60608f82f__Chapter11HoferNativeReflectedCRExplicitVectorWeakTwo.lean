import CannasHarness.Chapter11HoferNativeCRVectorFirstWeakDerivative
import CannasHarness.Chapter11HoferNativeCRVectorSecondWeakAssembly

/-! Explicit weak-derivative characterization on one true local
ball for the given reflected curve. There is one W-valued pair
array for the Hessian, the true native first partials, actual L²
membership, and signed Bochner identities for genuine C¹ tests.
No identification with a stock Sobolev space is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15700000
set_option synthInstance.maxHeartbeats 780000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRWeakFirst (f : P→W) (i : Fin 2) (z : P) : W :=
  fderiv ℝ f z (nativeHoferCRWeakAxis i)

def NativeHoferCRWeakVectorTestIdentity
    (μ : Measure P) (F G : P→W) (φ : P→ℝ) (v : P) : Prop :=
  Integrable (fun z=>φ z • G z) μ ∧
  Integrable (fun z=>fderiv ℝ φ z v • F z) μ ∧
    (∫ z,φ z • G z ∂μ)=-(∫ z,fderiv ℝ φ z v • F z ∂μ)

/-- Direct L² and weak test conditions, with actual first partials
and a single two-by-two array of W-valued weak second partials. -/
structure NativeHoferCRExplicitVectorWeakTwo (μ : Measure P) (f : P→W) (S : Set P) : Prop where
  value_memLp : MemLp f 2 μ
  first_memLp : ∀ i : Fin 2,MemLp (nativeHoferCRWeakFirst f i) 2 μ
  first_tests : ∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆S→
    NativeHoferCRWeakVectorTestIdentity μ f (nativeHoferCRWeakFirst f i) φ (nativeHoferCRWeakAxis i)
  second_data : ∃ H : Fin 2→Fin 2→P→W,(∀ i j,MemLp (H i j) 2 μ)∧
    ∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ (nativeHoferCRWeakFirst f i) (H i j) φ (nativeHoferCRWeakAxis j)

private theorem native_hofer_CR_weak_integral_restrict_of_zero_outside
    (ν₀ : Measure P) {S R : Set P} (hSR : S⊆R) (u : P→W) (hu : ∀ z∉S,u z=0) :
    (∫ z in S,u z ∂ν₀)=∫ z in R,u z ∂ν₀ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hu).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>hu z (fun hs=>hz (hSR hs)))).symm

private theorem native_hofer_CR_weak_test_identity_restrict
    (ν₀ : Measure P) {S R : Set P} (hSR : S⊆R)
    (F G : P→W) (φ : P→ℝ) (v : P) (hφ : tsupport φ⊆S)
    (h : NativeHoferCRWeakVectorTestIdentity (ν₀.restrict R) F G φ v) :
    NativeHoferCRWeakVectorTestIdentity (ν₀.restrict S) F G φ v := by
  have hMeasure := Measure.restrict_mono_set ν₀ hSR
  refine ⟨h.1.mono_measure hMeasure,h.2.1.mono_measure hMeasure,?_⟩
  have hL := native_hofer_CR_weak_integral_restrict_of_zero_outside ν₀ hSR (fun z=>φ z • G z)
    (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport (fun ht=>hz (hφ ht)),zero_smul])
  have hR := native_hofer_CR_weak_integral_restrict_of_zero_outside ν₀ hSR (fun z=>fderiv ℝ φ z v • F z)
    (fun z hz=>by rw [fderiv_of_notMem_tsupport ℝ (fun ht=>hz (hφ ht)),zero_apply,zero_smul])
  exact hL.trans (h.2.2.trans (congrArg Neg.neg hR.symm))

theorem native_hofer_CR_explicit_weak_two_restrict_to_test_domain
    (ν₀ : Measure P) (f : P→W) {S R : Set P} (hSR : S⊆R)
    (h : NativeHoferCRExplicitVectorWeakTwo (ν₀.restrict R) f S) :
    NativeHoferCRExplicitVectorWeakTwo (ν₀.restrict S) f S := by
  have hMeasure := Measure.restrict_mono_set ν₀ hSR
  refine ⟨h.value_memLp.mono_measure hMeasure,fun i=>(h.first_memLp i).mono_measure hMeasure,?_,?_⟩
  · intro i φ hc hs
    exact native_hofer_CR_weak_test_identity_restrict ν₀ hSR f (nativeHoferCRWeakFirst f i) φ _
      hs (h.first_tests i φ hc hs)
  · obtain ⟨H,hH,hTest⟩ := h.second_data
    refine ⟨H,fun i j=>(hH i j).mono_measure hMeasure,?_⟩
    intro i j φ hc hs
    exact native_hofer_CR_weak_test_identity_restrict ν₀ hSR (nativeHoferCRWeakFirst f i) (H i j) φ _
      hs (hTest i j φ hc hs)

theorem actual_native_hofer_CR_explicit_vector_weak_two_on_rectangle
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    {S : Set P} (hS : S⊆Ioo a b×ˢIoo c d)
    (hSc : ∀ e : P,∃ A≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ v : P,(v=domainS∨v=domainT)→
      NativeHoferCRActualTestLpTwoRepresentative f ℓ e v S a b c d A) :
    NativeHoferCRExplicitVectorWeakTwo (nativeHoferCRRectMeasure a b c d) f S := by
  let μ := nativeHoferCRRectMeasure a b c d
  have hValue : MemLp f 2 μ := native_hofer_CR_rectangle_vector_memLp_two a b c d f (hf.continuousOn.mono hR)
  have hDf := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR
  have hFirst (i : Fin 2) : MemLp (nativeHoferCRWeakFirst f i) 2 μ :=
    native_hofer_CR_rectangle_vector_memLp_two a b c d _ (hDf.clm_apply continuousOn_const)
  refine ⟨hValue,hFirst,?_,?_⟩
  · intro i φ hc hφ
    exact native_hofer_CR_vector_first_weak_test_rectangle f hU hf a b c d hab hcd hR φ hc
      (hφ.trans hS) (nativeHoferCRWeakAxis i) (native_hofer_CR_weak_axis_scope i)
  · have hArr (i j : Fin 2) : ∃ H : P→W,MemLp H 2 μ∧
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆S→
          NativeHoferCRWeakVectorTestIdentity μ (nativeHoferCRWeakFirst f i) H φ (nativeHoferCRWeakAxis j) := by
      obtain ⟨A,_hA,hA'⟩ := hSc (nativeHoferCRWeakAxis i)
      exact native_hofer_CR_vector_second_from_actual_scalar_representatives f hU hf a b c d hR
        (nativeHoferCRWeakAxis i) (nativeHoferCRWeakAxis j) S A (fun k=>
          hA' (nativeHoferCRWeakTargetCoordinate k) (native_hofer_CR_weak_target_projection_le_one k)
            (nativeHoferCRWeakAxis j) (native_hofer_CR_weak_axis_scope j))
    choose H hH hTest using hArr
    exact ⟨H,hH,hTest⟩

theorem actual_native_hofer_reflected_CR_explicit_vector_weak_two_on_one_ball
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
    ∃ ε>0,ball p ε⊆U ∧
      NativeHoferCRExplicitVectorWeakTwo (Measure.restrict ν (ball p ε)) f (ball p ε) := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨a,b,c,d,ε,hε,hS,hR,hSc⟩ :=
    actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_representative C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hpR := hS (mem_ball_self hε)
  have hab : a≤b := hpR.1.1.le.trans hpR.1.2.le
  have hcd : c≤d := hpR.2.1.le.trans hpR.2.2.le
  have hSR : ball p ε⊆nativeHoferCRTestRectangle a b c d :=
    hS.trans (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  have hSU : ball p ε⊆U := hSR.trans ((native_hofer_CR_rectangle_subset_closed a b c d).trans hR)
  have h := actual_native_hofer_CR_explicit_vector_weak_two_on_rectangle f hU hF a b c d hab hcd hR hS hSc
  exact ⟨ε,hε,hSU,native_hofer_CR_explicit_weak_two_restrict_to_test_domain ν f hSR h⟩
#print axioms native_hofer_CR_explicit_weak_two_restrict_to_test_domain
#print axioms actual_native_hofer_CR_explicit_vector_weak_two_on_rectangle
#print axioms actual_native_hofer_reflected_CR_explicit_vector_weak_two_on_one_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary

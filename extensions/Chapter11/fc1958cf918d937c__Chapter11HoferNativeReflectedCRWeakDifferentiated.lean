import CannasHarness.Chapter11HoferNativeCRMatchingBranchesWeakProduct

/-! The explicit native weak Hessian of the actual reflected curve
satisfies the differentiated CR equation in genuine C¹ tests, now
without assuming that the spatial first partial is C¹. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 790000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_CR_weak_differentiated_on_one_ball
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
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let G := fun (j : Fin 2)=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis j)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ H : Fin 2→Fin 2→P→W,(∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (nativeHoferCRWeakFirst f i) (H i j)
            φ (nativeHoferCRWeakAxis j)) ∧
        ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>φ z • (A z (H 0 j z)+G j z (nativeHoferCRWeakFirst f 0 z))) μ ∧
          (∫ z,φ z • H 1 j z ∂μ)=
            ∫ z,φ z • (A z (H 0 j z)+G j z (nativeHoferCRWeakFirst f 0 z)) ∂μ := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let L := nativeHoferReflectionLeftBranch C f
  let R := nativeHoferReflectionRightBranch C f
  let G := fun (j : Fin 2)=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis j)
  obtain ⟨ε₀,hε₀,hεU,hSecond⟩ :=
    actual_native_hofer_reflected_CR_explicit_vector_weak_two_on_one_ball C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hBr := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨ρ,hρ,K,hρU,_hLip,hJ⟩ := hBr.commonLocalBound p hp
  let ε := min ε₀ ρ
  have hε : 0<ε := lt_min hε₀ hρ
  have hE : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hρE : ball p ε⊆ball p ρ := ball_subset_ball (min_le_right ..)
  have hUε := hE.trans hεU
  let μ₀ := Measure.restrict ν (ball p ε₀)
  let μ := Measure.restrict ν (ball p ε)
  have hCut : NativeHoferCRExplicitVectorWeakTwo μ₀ f (ball p ε) := by
    refine ⟨hSecond.value_memLp,hSecond.first_memLp,?_,?_⟩
    · intro i φ hφ hS
      exact hSecond.first_tests i φ hφ (hS.trans hE)
    · obtain ⟨H,hH,hT⟩ := hSecond.second_data
      exact ⟨H,hH,fun i j φ hφ hS=>hT i j φ hφ (hS.trans hE)⟩
  have hReady : NativeHoferCRExplicitVectorWeakTwo μ f (ball p ε) :=
    native_hofer_CR_explicit_weak_two_restrict_to_test_domain ν f hE hCut
  obtain ⟨H,hH,hTest⟩ := hReady.second_data
  refine ⟨ε,hε,hUε,H,hH,hTest,?_⟩
  intro j φ hφ hS
  let e := nativeHoferCRWeakAxis j
  let Qs := nativeHoferCRWeakFirst f 0
  let Qt := nativeHoferCRWeakFirst f 1
  have hL : ContDiffOn ℝ 1 L (ball p ε) := hBr.leftC1.mono hUε
  have hR : ContDiffOn ℝ 1 R (ball p ε) := hBr.rightC1.mono hUε
  have hLeft (z : P) (hz : z∈ball p ε) (hs : z.1≤0) : A z=L z := hBr.eqLeft ⟨hUε hz,hs⟩
  have hRight (z : P) (hz : z∈ball p ε) (hs : 0≤z.1) : A z=R z := hBr.eqRight ⟨hUε hz,hs⟩
  have hJets (z : P) (hz : z∈ball p ε) : ‖fderiv ℝ L z‖≤(K:ℝ) ∧ ‖fderiv ℝ R z‖≤(K:ℝ) := by
    let t := hJ z (hρE hz)
    exact ⟨t.1,t.2.1⟩
  have h :=
    native_hofer_CR_matching_branches_weak_product_on_ball p ε (K:ℝ) hε hp₀ K.coe_nonneg
      A L R hL hR hLeft hRight hJets Qs (H 0 j) e (hReady.first_memLp 0) (hH 0 j)
      (hTest 0 j) φ hφ hS
  have hCReq : (fun z=>fderiv ℝ φ z e • Qt z)=ᵐ[μ]fun z=>fderiv ℝ φ z e • A z (Qs z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact congrArg (fun x : W=>fderiv ℝ φ z e • x) (hCR z (hUε hz))
  have hT := hTest 1 j φ hφ hS
  exact ⟨h.1,hT.2.2.trans ((congrArg Neg.neg (integral_congr_ae hCReq)).trans h.2.2.symm)⟩

#print axioms actual_native_hofer_reflected_CR_weak_differentiated_on_one_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary

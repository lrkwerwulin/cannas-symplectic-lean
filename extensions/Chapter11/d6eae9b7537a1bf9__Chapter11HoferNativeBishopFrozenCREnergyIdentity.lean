import CannasHarness.Chapter11HoferNativeBishopFrozenCRMetric

/-! Exact constant-operator CR energy on actual product Lebesgue.
The cross term is a sum of true scalar Jacobians; paired Stokes
with trace zero makes its integral vanish. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

omit [FiniteDimensional ℝ F] in
theorem native_bishop_frozen_CR_metric_term_expansion (L : F→L[ℝ]ℝ) (K : F→L[ℝ]F)
    (hK : ∀ v,K (K v)=-v) (p q : F) :
    nativeBishopCRMetricTerm L K (q-K p)=
      (nativeBishopCRMetricTerm L K p+nativeBishopCRMetricTerm L K q)-
        2*(L (K p)*L q-L (K q)*L p) := by
  simp only [nativeBishopCRMetricTerm,map_sub,hK,map_neg]
  ring

theorem native_bishop_frozen_CR_true_rectangle_metric_identity
    (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (hK : ∀ v,K (K v)=-v)
    (f : P→F) (hf : ContDiff ℝ ∞ f) (a b c d : ℝ)
    (hab : a≤b) (hcd : c≤d) (hFace : NativeHoferCRTestZeroFaces f a b c d) :
    nativeHoferCRRectIntegral a b c d
        (fun z=>nativeBishopCRMetricSquare B K (nativeBishopFrozenCR K f z))=
      nativeHoferCRRectIntegral a b c d (fun z=>
        nativeBishopCRMetricSquare B K (fderiv ℝ f z domainS)+
        nativeBishopCRMetricSquare B K (fderiv ℝ f z domainT)) := by
  let Q := nativeBishopCRMetricSquare B K
  let L := nativeBishopCRCoord B
  let S := nativeBishopCRJet f domainS
  let T := nativeBishopCRJet f domainT
  let G := fun z=>Q (S z)+Q (T z)
  let J := fun i z=>nativeHoferCRTestJacobian (fun y=>L i (K (f y))) (fun y=>L i (f y)) z
  let μ := nativeHoferCRRectMeasure a b c d
  have hS : Continuous S := native_hofer_CR_test_partial_continuous f hf domainS
  have hT : Continuous T := native_hofer_CR_test_partial_continuous f hf domainT
  have hG : Integrable G μ :=
    native_hofer_CR_rectangle_integrable a b c d _ (((native_bishop_CR_frozen_metric_continuous B K).comp hS).add
      ((native_bishop_CR_frozen_metric_continuous B K).comp hT)).continuousOn
  have hSmooth₁ (i : ι) : ContDiff ℝ ∞ (fun y=>L i (K (f y))) :=
    (L i).contDiff.comp (K.contDiff.comp hf)
  have hSmooth₂ (i : ι) : ContDiff ℝ ∞ (fun y=>L i (f y)) := (L i).contDiff.comp hf
  have hLift₁ (i : ι) (z e : P) :
      fderiv ℝ (fun y=>L i (K (f y))) z e=L i (K (fderiv ℝ f z e)) := by
    have h := (L i).hasFDerivAt.comp z (K.hasFDerivAt.comp z
      ((hf.differentiable (by simp) z).hasFDerivAt))
    exact congrArg (fun L₀ : P→L[ℝ]ℝ=>L₀ e) h.fderiv
  have hLift₂ (i : ι) (z e : P) :
      fderiv ℝ (fun y=>L i (f y)) z e=L i (fderiv ℝ f z e) := by
    have h := (L i).hasFDerivAt.comp z ((hf.differentiable (by simp) z).hasFDerivAt)
    exact congrArg (fun L₀ : P→L[ℝ]ℝ=>L₀ e) h.fderiv
  have hPoint (z : P) : Q (nativeBishopFrozenCR K f z)=G z-2*∑ i,J i z := by
    change (∑ i,nativeBishopCRMetricTerm (L i) K (T z-K (S z)))=
      ((∑ i,nativeBishopCRMetricTerm (L i) K (S z))+
        ∑ i,nativeBishopCRMetricTerm (L i) K (T z))-2*∑ i,J i z
    rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change nativeBishopCRMetricTerm (L i) K (T z-K (S z))=
      nativeBishopCRMetricTerm (L i) K (S z)+nativeBishopCRMetricTerm (L i) K (T z)-2*J i z
    simp only [J,nativeHoferCRTestJacobian,hLift₁,hLift₂]
    exact native_bishop_frozen_CR_metric_term_expansion (L i) K hK (S z) (T z)
  have hJInt (i : ι) : Integrable (J i) μ :=
    native_hofer_CR_rectangle_integrable a b c d _
      (native_hofer_CR_test_scalar_jacobian_continuous _ _ (hSmooth₁ i) (hSmooth₂ i)).continuousOn
  have hJSum : Integrable (fun z=>∑ i,J i z) μ :=
    integrable_finsetSum Finset.univ (fun i _=>hJInt i)
  have hZero (i : ι) : nativeHoferCRRectIntegral a b c d (J i)=0 := by
    have hComp : NativeHoferCRTestZeroFaces (fun y=>L i (K (f y))) a b c d :=
      hFace.comp_zero (fun v=>L i (K v)) (by simp)
    exact actual_native_hofer_CR_test_jacobian_integral_zero _ _ (hSmooth₁ i) (hSmooth₂ i)
      a b c d hab hcd hComp
  have hCancel : (∫ z,∑ i,J i z ∂μ)=0 := by
    rw [integral_finsetSum Finset.univ (fun i _=>hJInt i)]
    exact Finset.sum_eq_zero (fun i _=>hZero i)
  change (∫ z,Q (nativeBishopFrozenCR K f z) ∂μ)=∫ z,G z ∂μ
  simp only [hPoint]
  rw [integral_sub hG (hJSum.const_mul 2),integral_const_mul,hCancel,mul_zero,sub_zero]

#print axioms native_bishop_frozen_CR_true_rectangle_metric_identity
end CannasHarness.Smooth.Ch11HoferNativeBubble

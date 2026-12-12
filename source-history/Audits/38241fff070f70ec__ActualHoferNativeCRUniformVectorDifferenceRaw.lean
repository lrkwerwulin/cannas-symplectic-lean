import CannasHarness.Chapter11HoferNativeReflectedCRDifferenceLocalUniform

/-! Independent literal test of a step-uniform first-order estimate.
The derivative is the actual derivative of the C¹ cutoff quotient,
not a weak second derivative of the original curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13800000
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace ActualHoferNativeCRUniformVectorDifferenceRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem true_vector_difference_cutoff_energy_is_uniform_in_step
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) {U : Set P} (hU : IsOpen U) (hConv : Convex ℝ U)
    (hχ : ContDiff ℝ 1 χ) (hf : ContDiffOn ℝ 1 f U) {K : NNReal} (hLip : LipschitzOnWith K C U)
    {M : ℝ} (hM : 0≤M) (hD : ∀ z∈U,‖fderiv ℝ f z‖≤M)
    (hCR : ∀ z∈U,fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS))
    (a b c d : ℝ) (hRect : Icc a b×ˢIcc c d⊆U)
    (hS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hNear : ∀ z∈Icc a b×ˢIcc c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (e : P) :
    ∃ B≥0,∃ δ>0,∀ h : ℝ,h≠0→‖h • e‖<δ→
      let w := fun z=>χ z • (h⁻¹ • (f (z+h • e)-f z))
      ContDiff ℝ 1 w ∧
      (∫ z in (Ioc a b×ˢIoc c d),
        let s := fderiv ℝ w z domainS
        let t := fderiv ℝ w z domainT
        (s.1.1^2+s.1.2^2+s.2.1^2+s.2.2^2)+(t.1.1^2+t.1.2^2+t.2.1^2+t.2.2^2)
        ∂((volume : Measure ℝ).prod volume))≤
        16*B^2*(nativeHoferCRRectMeasure a b c d).real univ := by
  obtain ⟨B,hB,δ,hδ,hA⟩ := actual_native_hofer_CR_uniform_difference_cutoff_energy C χ f hU hConv
    hχ hf hLip hM hD hCR a b c d hRect hS hNear e
  refine ⟨B,hB,δ,hδ,fun h hh hs=>?_⟩
  have he := hA h hh hs
  exact ⟨he.1,he.2.2.2⟩

#check actual_native_hofer_reflected_CR_vector_difference_uniform_energy_near_axis
#print axioms true_vector_difference_cutoff_energy_is_uniform_in_step
end ActualHoferNativeCRUniformVectorDifferenceRaw

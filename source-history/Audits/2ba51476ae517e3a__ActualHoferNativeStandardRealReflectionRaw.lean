import CannasHarness.Chapter11HoferNativeHolomorphicRealBoundaryReflection

/-! Literal use in the actual four-real-dimensional target chart:
normal sign, real/imaginary parity, the two-sided standard equation,
and complex differentiability into the actual product ℂ². -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Function
open scoped ContDiff Topology ComplexConjugate
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

theorem raw_actual_native_hofer_standard_reflection_four_dimensional
    (v : P→P×P) {U : Set P} (hU : IsOpen U)
    (hSym : ∀ z∈U,(-z.1,z.2)∈U)
    (hEdge : ∀ z∈U,z.1=0→(v z).2=0)
    (hDiff : ContDiffOn ℝ 1 v (U∩{z : P|z.1≤0}))
    (hCR : ∀ z∈U∩{z : P|z.1<0},
      fderiv ℝ v z ((0:ℝ),1)=(-(fderiv ℝ v z ((1:ℝ),0)).2,(fderiv ℝ v z ((1:ℝ),0)).1)) :
    let f := fun z : P=>if z.1≤0 then v z else ((v (-z.1,z.2)).1,-(v (-z.1,z.2)).2)
    let L := U∩{z : P|z.1≤0}
    let complex := fun z : ℂ=>
      (Complex.equivRealProdCLM.symm ((f (CE z)).1.1,(f (CE z)).2.1),
        Complex.equivRealProdCLM.symm ((f (CE z)).1.2,(f (CE z)).2.2))
    ContDiffOn ℝ 1 f U ∧ EqOn f v L ∧
    (∀ z∈U,f (-z.1,z.2)=((f z).1,-(f z).2)) ∧
    EqOn (fderiv ℝ f) (fderivWithin ℝ v L) L ∧
    (∀ z∈U,fderiv ℝ f z ((0:ℝ),1)=(-(fderiv ℝ f z ((1:ℝ),0)).2,(fderiv ℝ f z ((1:ℝ),0)).1)) ∧
    DifferentiableOn ℂ complex (CE ⁻¹' U) := by
  have hM : MapsTo nativeHoferSourceMirror U U := hSym
  obtain ⟨hF,hL,hParity,hDL,_,hEquation⟩ :=
    actual_native_hofer_standard_real_boundary_reflection v hU hM hEdge hDiff hCR
  refine ⟨hF,hL,hParity,hDL,hEquation,?_⟩
  have hX := (actual_native_hofer_holomorphic_real_boundary_reflection
    (ContinuousLinearMap.fst ℝ ℝ ℝ) v hU hM hEdge hDiff hCR).2.1
  have hY := (actual_native_hofer_holomorphic_real_boundary_reflection
    (ContinuousLinearMap.snd ℝ ℝ ℝ) v hU hM hEdge hDiff hCR).2.1
  exact hX.prodMk hY

#print axioms raw_actual_native_hofer_standard_reflection_four_dimensional

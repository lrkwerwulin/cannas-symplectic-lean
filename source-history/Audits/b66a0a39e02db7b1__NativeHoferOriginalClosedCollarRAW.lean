import CannasHarness.Chapter11HoferNativeActualBishopClosedCollarEmbedding

/-! Literal unit-disk collar and full original-disk inverse image. -/
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "e" => Complex.equivRealProdCLM.symm
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {ι : P→M} {K : Set P}

theorem rawHofer1993ActualClosedRoundCollarIsolated
    (F : NativeFixedCharacteristicBishopFamily α X J 1 ι K)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk 1,∃ y∈nativeHoferRoundClosedDisk 1,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (hBoundary : IsEmbedding (fun x : nativeRoundBoundary 1=>F.projection n x.val)) :
    ∃ ε>0, ε<1 ∧
      let A := {x : P | x∈nativeHoferRoundClosedDisk 1 ∧ 1-ε≤‖e x‖}
      IsEmbedding (fun x : A=>(F.height n x.val,F.projection n x.val)) ∧
      nativeHoferRoundClosedDisk 1∩(fun z=>(F.height n z,F.projection n z)) ⁻¹'
        ((fun z=>(F.height n z,F.projection n z)) '' A)=A :=
  actual_native_bishop_original_closed_round_collar_isolated_embedding_of_boundary_embedding
    F zero_lt_one hα hX hPos n hNC hBoundary zero_lt_one
end

#check actual_native_bishop_closed_round_boundary_height_contact_pair_jet_injective
#print axioms rawHofer1993ActualClosedRoundCollarIsolated
#print axioms actual_native_bishop_nonconstant_true_boundary_has_open_lift_local_injectivity

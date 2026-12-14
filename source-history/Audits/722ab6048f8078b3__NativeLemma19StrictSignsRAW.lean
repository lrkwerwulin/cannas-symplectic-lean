import CannasHarness.Chapter11HoferNativeLemma19SingleRoundDisk

/-! Literal surface geometry checks, with all dependencies introduced
only through the exact new final interface above. -/
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {r : ℝ}

theorem rawActualHofer1993Lemma19StrictSigns
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (a : P→ℝ) (u : P→M) {U : Set P} (hU : IsOpen U) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈nativeHoferRoundDisk r,CylindricalCRAt α X (J (u z)) u a z)
    (hB : ∀ z∈nativeRoundBoundary r,a z=0)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (a x,u x)≠(a y,u y)) :
    0<nativeDiskSignedBoundaryAction α u r ∧
    (∀ z∈nativeHoferRoundDisk r,a z<0) ∧
    (∀ p∈nativeRoundBoundary r,0<nativeHoferOriginalOutwardHeightJet r a p) ∧
    ∀ t : ℝ, 0<Form.eval₁ α (u (nativeHoferCircle r t))
      (mfderiv IR IE (u∘nativeHoferCircle r) t (1:ℝ)) ∧
      Function.Injective (show ℝ→L[ℝ]E from mfderiv IR IE (u∘nativeHoferCircle r) t) :=
  actual_native_hofer_lemma19_single_round_disk_signed_contact_and_immersion hr hα hX hPos
    u a 0 hU hD hu ha hCR hB hNC
end

#check actual_native_bishop_original_horizontal_is_literal_contact_exterior_pair
#check actual_native_bishop_nonconstant_original_boundary_transverse_to_characteristic_filling
#print axioms rawActualHofer1993Lemma19StrictSigns
#print axioms actual_native_bishop_original_horizontal_is_literal_contact_exterior_pair
#print axioms actual_native_bishop_nonconstant_original_boundary_transverse_to_characteristic_filling

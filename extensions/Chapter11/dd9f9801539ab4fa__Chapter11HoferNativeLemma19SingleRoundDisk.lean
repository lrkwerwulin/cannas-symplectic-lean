import CannasHarness.Chapter11HoferNativeLemma19ActualBoundaryTransverse

/-! The direct round-disk statement uses only the actual smooth
pseudoholomorphic lift, constant boundary height and compatible
contact data. It does not require a genuine family, injectivity of
the projection, or a filling in order to obtain the strict signs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}

def nativeHoferLemma19FixedRowsOfSingleRoundDisk
    (u : P→M) (a : P→ℝ) (r b : ℝ) {U : Set P} (hU : IsOpen U) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈nativeHoferRoundDisk r,CylindricalCRAt α X (J (u z)) u a z)
    (hB : ∀ z∈nativeRoundBoundary r,a z=b) :
    NativeFixedCharacteristicBishopFamily α X J r u (nativeHoferRoundClosedDisk r) where
  projection := fun _=>u
  height := fun _=>a
  filling := fun _=>id
  boundaryHeight := fun _=>b
  neighborhood := fun _=>U
  isOpen_neighborhood := fun _=>hU
  roundClosed_subset := fun _=>hD
  projection_smooth := fun _=>hu
  height_smooth := fun _=>ha
  filling_smooth := fun _=>contDiff_id.contDiffOn
  disk_CR := fun _=>hCR
  disk_constant_height := fun _=>hB
  filling_injective := fun _ _ _ _ _ h=>h
  filling_image := fun _ _ h=>h
  boundary_filling := fun _ _ _=>rfl

theorem actual_native_hofer_lemma19_single_round_disk_signed_contact_and_immersion
    [T2Space M] {r : ℝ} (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (u : P→M) (a : P→ℝ) (b : ℝ) {U : Set P} (hU : IsOpen U) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈nativeHoferRoundDisk r,CylindricalCRAt α X (J (u z)) u a z)
    (hB : ∀ z∈nativeRoundBoundary r,a z=b)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (a x,u x)≠(a y,u y)) :
    0<nativeDiskSignedBoundaryAction α u r ∧
    (∀ z∈nativeHoferRoundDisk r,a z<b) ∧
    (∀ p∈nativeRoundBoundary r,0<nativeHoferOriginalOutwardHeightJet r a p) ∧
    ∀ t : ℝ, 0<Form.eval₁ α (u (nativeHoferCircle r t)) (nativeHoferLemma19BoundaryDerivative (E:=E) u r t 1) ∧
      Function.Injective (nativeHoferLemma19BoundaryDerivative (E:=E) u r t) := by
  let F := nativeHoferLemma19FixedRowsOfSingleRoundDisk (α:=α) (X:=X) (J:=J) u a r b hU hD hu ha hCR hB
  refine ⟨actual_native_bishop_nonconstant_original_round_disk_positive_signed_action F hr hα hX hPos 0 hNC,?_⟩
  exact ⟨actual_native_bishop_nonconstant_original_round_height_strict_below_boundary F hr hα hX hPos 0 hNC,
    actual_native_bishop_nonconstant_original_round_strict_outward_height F hr hα hX hPos 0 hNC,
    actual_native_bishop_nonconstant_original_boundary_contact_strict_and_immersed F hr hα hX hPos 0 hNC⟩

#print axioms nativeHoferLemma19FixedRowsOfSingleRoundDisk
#print axioms actual_native_hofer_lemma19_single_round_disk_signed_contact_and_immersion
end CannasHarness.Smooth.Ch11HoferNativeBoundary

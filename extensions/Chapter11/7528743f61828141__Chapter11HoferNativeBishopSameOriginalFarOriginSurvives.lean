import CannasHarness.Chapter11HoferNativeBishopTrueOriginNonconstant

/-! Literal application to the observed unweighted selected Bishop
affine rows. Their verified origin half-unit bound is inherited
from the exact original normalization, not a new hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1090000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "G" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_far_affine_origin_nonconstant
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (hκ : StrictMono κ) {g : P→G}
    (W : NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g (0:P))
    {η : ℝ} (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    ∃ (φ : ℕ→ℕ) (D : P→P→L[ℝ]F),
      StrictMono (κ∘φ) ∧ NativeBishopOriginalOriginNonconstant B φ D := by
  obtain ⟨φ,D,h⟩ := B.original_origin_from_actual_observed_lower hj hη
    (Eventually.of_forall (fun n=>(actual_native_bishop_same_far_affine_observed_estimate Bishop j hj S (κ n)).2.1))
  exact ⟨φ,D,hκ.comp h.local_actual_C1.strict_subsequence,h⟩

#print axioms actual_native_bishop_original_far_affine_origin_nonconstant
end CannasHarness.Smooth.Ch11HoferNativeBubble

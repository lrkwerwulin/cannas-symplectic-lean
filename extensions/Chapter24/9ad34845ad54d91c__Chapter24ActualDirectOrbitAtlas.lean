import CannasHarness.Chapter24ActualDirectZeroLevelAction
import CannasHarness.Chapter24NativeCompactFreeOrbitProjection

/-! Specialize the already verified native compact-free orbit
atlas and projection to the actual original G-action on the
literal direct zero level, without reworking the staged quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectOrbitAtlas
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitCommonModel
open Ch24NativeCompactFreeOrbit Ch24NativeCompactFreeOrbitProjection

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "P" => NativeDirectZeroLevel μ
local notation "S" => NativeDirectZeroLevelModel D E
local notation "IS" => 𝓘(ℝ,S)
local notation "A" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "AM" => actual_directZeroLevel_isManifold ψ w μ hm hFree
local notation "a" => actualDirectZeroLevelSmoothAction ψ w μ hm hFree
local notation "hf" => actual_directZeroLevelAction_free ψ w μ hm hFree

abbrev NativeDirectOrbitQuotient : Type :=
  letI := A
  NativeActionOrbitQuotient a

abbrev NativeDirectOrbitModel (D E : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  NativeOrbitCommonCoordinates D (NativeDirectZeroLevelModel D E)

local notation "Q" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "F" => NativeDirectOrbitModel D E
local notation "IF" => 𝓘(ℝ,F)

def actualDirectOrbitProjection : P → Q :=
  letI := A
  nativeActionOrbitProjection a

local notation "q" => actualDirectOrbitProjection ψ w μ hm hFree

omit [CompactSpace G] [T2Space M] in
theorem actual_directOrbitProjection_eq_iff (x y : P) :
    letI := A
    q x = q y ↔ ∃ g : G, (a).action g y = x := by
  letI := A
  exact nativeActionOrbitProjection_eq_iff a x y

omit [CompactSpace G] [T2Space M] in
theorem actual_directOrbitProjection_openQuotient : IsOpenQuotientMap q := by
  letI := A
  exact nativeActionOrbitProjection_openQuotient a

/-- The actual original orbit topology equipped with the common
Euclidean atlas from its own saturated smooth action charts. -/
@[reducible]
def actualDirectOrbitChartedSpace : ChartedSpace F Q := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact nativeCompactFreeOrbitChartedSpace a hf

local notation "AQ" => actualDirectOrbitChartedSpace ψ w μ hm hFree

theorem actualDirectOrbitIsManifold :
    letI := AQ
    IsManifold IF ∞ Q := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact nativeCompactFreeOrbitIsManifold a hf

/-- The exact native chart source around the given original class. -/
def actualDirectOrbitSectionDomain (p : P) : Opens Q := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact nativeCompactFreeOrbitSectionDomain a hf p

local notation "U" => actualDirectOrbitSectionDomain ψ w μ hm hFree

theorem actual_directOrbitProjection_smooth :
    letI := A
    letI := AQ
    ContMDiff IS IF ∞ q := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact native_compactFreeOrbitProjection_smooth a hf

theorem actual_directOrbitProjection_localSectionThrough (p : P) :
    letI := A
    letI := AQ
    ∃ (b : U p) (s : U p → P), b.val = q p ∧ s b = p ∧
      (∀ z : U p, q (s z) = z.val) ∧ ContMDiff IF IS ∞ s := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact native_compactFreeOrbitProjection_sectionThrough a hf p

theorem actual_directOrbitProjection_mfderiv_surjective (p : P) :
    letI := A
    letI := AQ
    Surjective (mfderiv IS IF q p) := by
  letI := A
  letI : IsManifold IS ∞ P := AM
  exact native_compactFreeOrbitProjection_mfderiv_surjective a hf p

#print axioms actualDirectOrbitProjection
#print axioms actual_directOrbitProjection_eq_iff
#print axioms actual_directOrbitProjection_openQuotient
#print axioms actualDirectOrbitChartedSpace
#print axioms actualDirectOrbitIsManifold
#print axioms actual_directOrbitProjection_smooth
#print axioms actual_directOrbitProjection_localSectionThrough
#print axioms actual_directOrbitProjection_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualDirectOrbitAtlas


import CannasHarness.Chapter24ActualSecondWindowResidualAction
import CannasHarness.Chapter24NativeCompactFreeOrbitAtlas

/-! The true orbit atlas on the actual residual zero level, with
its original quotient relation and topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstOrbitHausdorff Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitCommonModel Ch24NativeCompactFreeOrbit

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H) (hN : IsClosed (N : Set G))
  (hψ : ψ.IsSymplectic w)

local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion
local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "M₂" => actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ
local notation "δ" => actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
local notation "hf" => actual_secondWindowResidualAction_free ψ w μ hm N e hN hψ

/-- The literal orbit quotient by the original lifted residual
G/N action on the same original residual zero subtype. -/
abbrev NativeSecondWindowOrbitQuotient : Type :=
  letI := A₂
  NativeActionOrbitQuotient δ

abbrev NativeSecondWindowOrbitModel (C E H : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  NativeOrbitCommonCoordinates H (NativeSecondWindowLevelModel C E H)

local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "F₂" => NativeSecondWindowOrbitModel C E H
local notation "IF₂" => 𝓘(ℝ,F₂)

/-- The actual quotient projection, not a coordinate map. -/
def actualSecondWindowOrbitProjection : P → Q₂ :=
  letI := A₂
  nativeActionOrbitProjection δ

local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ

theorem actual_secondWindowOrbitProjection_openQuotient : IsOpenQuotientMap q₂ := by
  letI := A₂
  exact nativeActionOrbitProjection_openQuotient δ

/-- The genuine quotient chart uses the Hausdorff input in the
native compact free orbit atlas construction; no atlas replacement. -/
def actualSecondWindowOrbitChart (p : P) : OpenPartialHomeomorph Q₂ F₂ := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact nativeCompactFreeOrbitChart δ hf p

theorem actual_secondWindowOrbitChart_contains (p : P) :
    q₂ p ∈ (actualSecondWindowOrbitChart ψ w μ hm N e hN hψ p).source := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbitChart_contains δ hf p

@[reducible]
def actualSecondWindowOrbitChartedSpace : ChartedSpace F₂ Q₂ := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact nativeCompactFreeOrbitChartedSpace δ hf

theorem actualSecondWindowOrbitIsManifold :
    letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    IsManifold IF₂ ∞ Q₂ := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact nativeCompactFreeOrbitIsManifold δ hf

theorem actual_secondWindowOrbit_atlas_eq :
    letI := actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
    atlas F₂ Q₂ = range (actualSecondWindowOrbitChart ψ w μ hm N e hN hψ) := rfl

#print axioms actualSecondWindowOrbitProjection
#print axioms actual_secondWindowOrbitProjection_openQuotient
#print axioms actualSecondWindowOrbitChart
#print axioms actual_secondWindowOrbitChart_contains
#print axioms actualSecondWindowOrbitChartedSpace
#print axioms actualSecondWindowOrbitIsManifold
#print axioms actual_secondWindowOrbit_atlas_eq
end CannasHarness.Smooth.Ch24ActualSecondWindowOrbitAtlas

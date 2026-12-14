import CannasHarness.Chapter24ActualSecondWindowOrbitAtlas
import CannasHarness.Chapter24NativeCompactFreeOrbitProjection

/-! The genuine second projection is smooth, has local sections
through all original representatives, and has surjective actual
differential in the same genuine quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch24ActualSecondWindowOrbitProjection
open Ch24ActualFirstLevelOrbitChart Ch24NativeNormalResidualDual Ch24ActualFirstOrbitHausdorff
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24NativeCompactFreeOrbitProjection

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
local notation "c" => actualSecondWindowOrbitChart ψ w μ hm N e hN hψ
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "F₂" => NativeSecondWindowOrbitModel C E H
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "AQ₂" => actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ

/-- The actual open chart source on the same residual orbit space. -/
def actualSecondWindowOrbitSectionDomain (p : P) : Opens Q₂ :=
  ⟨(c p).source,(c p).open_source⟩

local notation "U" => actualSecondWindowOrbitSectionDomain ψ w μ hm N e hN hψ

theorem actual_secondWindowOrbitProjection_smooth :
    letI := A₂
    letI := AQ₂
    ContMDiff IK₂ IF₂ ∞ q₂ := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbitProjection_smooth δ hf

theorem actual_secondWindowOrbitProjection_localSectionThrough (p : P) :
    letI := A₂
    letI := AQ₂
    ∃ (b : U p) (s : U p → P), b.val = q₂ p ∧ s b = p ∧
      (∀ z : U p, q₂ (s z) = z.val) ∧ ContMDiff IF₂ IK₂ ∞ s := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbitProjection_sectionThrough δ hf p

theorem actual_secondWindowOrbitProjection_mfderiv_surjective (p : P) :
    letI := A₂
    letI := AQ₂
    Surjective (mfderiv IK₂ IF₂ q₂ p) := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbitProjection_mfderiv_surjective δ hf p

#print axioms actual_secondWindowOrbitProjection_smooth
#print axioms actual_secondWindowOrbitProjection_localSectionThrough
#print axioms actual_secondWindowOrbitProjection_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualSecondWindowOrbitProjection

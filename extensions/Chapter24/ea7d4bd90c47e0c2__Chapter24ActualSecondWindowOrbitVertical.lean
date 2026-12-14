import CannasHarness.Chapter24NativeCompactFreeOrbitVertical
import CannasHarness.Chapter24ActualSecondWindowOrbitProjection
import CannasHarness.Chapter24ActualSecondWindowLevelForm

/-! The actual vertical tangent of the literal second projection and
radical of its same restricted real two-form agree. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch24ActualSecondWindowOrbitVertical
open Ch24ActualFirstLevelOrbitChart Ch24NativeNormalResidualDual Ch24ActualFirstOrbitHausdorff
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualSecondWindowLevelForm Ch24NativeCompactFreeOrbitVertical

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

local notation "gen" => actualSecondWindowLevelGeneratorMap ψ w μ hm N e hN hψ
local notation "Ω" => actualSecondWindowLevelForm ψ w μ hm N e hN hψ

theorem actual_secondWindowOrbitProjection_mfderiv_ker (p : P) :
    letI := A₂
    letI := AQ₂
    (mfderiv IK₂ IF₂ q₂ p : K₂ →L[ℝ] F₂).ker = (gen p).range := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbitProjection_mfderiv_ker δ hf p

/-- The exact original pullback's radical is the actual second
quotient projection's vertical tangent, without descent yet. -/
theorem actual_secondWindowOrbitProjection_radical_eq_vertical (p : P) :
    letI := A₂
    letI := AQ₂
    let J : K₂ →L[ℝ] F₂ := mfderiv IK₂ IF₂ q₂ p
    {u : K₂ | ∀ v : K₂, Form.eval₂ Ω p u v = 0} = (J.ker : Set K₂) := by
  letI := A₂
  letI := AQ₂
  dsimp only
  rw [actual_secondWindowLevel_form_radical ψ w μ hm N e hN hψ p]
  exact congrArg (fun V : Submodule ℝ K₂ ↦ (V : Set K₂))
    (actual_secondWindowOrbitProjection_mfderiv_ker ψ w μ hm N e hN hψ p).symm

#print axioms actual_secondWindowOrbitProjection_mfderiv_ker
#print axioms actual_secondWindowOrbitProjection_radical_eq_vertical
end CannasHarness.Smooth.Ch24ActualSecondWindowOrbitVertical

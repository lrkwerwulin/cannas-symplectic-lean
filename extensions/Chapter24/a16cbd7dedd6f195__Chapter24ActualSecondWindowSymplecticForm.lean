import CannasHarness.Chapter24ActualSecondWindowReducedTwoFormRegularity

/-! Bundle the exact already proved second reduced tensor as a
symplectic form on the same original second orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch24ActualSecondWindowSymplecticForm
open Ch24ActualFirstLevelOrbitChart Ch24NativeNormalResidualDual Ch24ActualFirstOrbitSmoothAtlas
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualSecondWindowLevelForm Ch24ActualSecondWindowReducedTwoForm
open Ch24ActualSecondWindowReducedTwoFormRegularity Ch24ActualFirstOrbitSymplecticForm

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

local notation "Ω" => actualSecondWindowLevelForm ψ w μ hm N e hN hψ

local notation "eta₂" => actualSecondWindowReducedTwoForm ψ w μ hm N e hN hψ

local notation "MQ₂" => actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
local notation "Q₁F" => NativeFirstOrbitModel C E
local notation "AQ₁" => actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
local notation "MQ₁" => actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
local notation "eta₁" => actualFirstOrbitSymplecticForm ψ w μ hm N e.smoothInclusion hN hψ

/-- The identical tensor, now bundled with its proved three actual
properties. No smoothness, closedness or nondegeneracy is supplied. -/
def actualSecondWindowSymplecticForm :
    letI := AQ₂
    letI := MQ₂
    SymplecticForm F₂ Q₂ := by
  letI := AQ₂
  letI : IsManifold IF₂ ∞ Q₂ := MQ₂
  have h := actual_secondWindowReducedTwoForm_smooth_closed ψ w μ hm N e hN hψ
  exact ⟨eta₂,h.1,h.2,actual_secondWindowReducedTwoForm_nondegenerate ψ w μ hm N e hN hψ⟩

local notation "red₂" => actualSecondWindowSymplecticForm ψ w μ hm N e hN hψ

theorem actual_secondWindowSymplecticForm_sameTensor :
    letI := AQ₂
    letI := MQ₂
    (red₂).form = eta₂ := rfl

/-- The true second projection pulls the bundled tensor back to the
literal inclusion pullback of the true first symplectic form. -/
theorem actual_secondWindowSymplecticForm_pullback :
    letI := AQ₁
    letI := MQ₁
    letI := A₂
    letI := AQ₂
    letI := MQ₂
    Form.pullback q₂ (red₂).form = Form.pullback (E := K₂) (Subtype.val : P → Q) (eta₁).form :=
  actual_secondWindowReducedTwoForm_pullback ψ w μ hm N e hN hψ

/-- In the existing atlas the genuine symplectic form itself is
uniquely characterized by the exact original pullback equation. -/
theorem actual_secondWindowSymplecticForm_existsUnique :
    letI := A₂
    letI := AQ₂
    letI := MQ₂
    ∃! a : SymplecticForm F₂ Q₂, Form.pullback q₂ a.form = Ω := by
  letI := A₂
  letI := AQ₂
  letI : IsManifold IF₂ ∞ Q₂ := MQ₂
  have h := actual_secondWindowReducedTwoForm_pullback ψ w μ hm N e hN hψ
  refine ⟨red₂,h,?_⟩
  intro a ha
  have he : a.form = (red₂).form :=
    (actual_secondWindowReducedTwoForm_pullback_injective ψ w μ hm N e hN hψ) (ha.trans h.symm)
  obtain ⟨f,hf'⟩ := a
  change f = eta₂ at he
  subst f
  rfl

#print axioms actualSecondWindowSymplecticForm
#print axioms actual_secondWindowSymplecticForm_sameTensor
#print axioms actual_secondWindowSymplecticForm_pullback
#print axioms actual_secondWindowSymplecticForm_existsUnique
end CannasHarness.Smooth.Ch24ActualSecondWindowSymplecticForm

import CannasHarness.Chapter24NativeCompactFreeBasicTwoForm
import CannasHarness.Chapter24ActualSecondWindowOrbitVertical

/-! The actual continuous alternating tensor on the same second
orbit quotient, independently of representative and tangent lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch24ActualSecondWindowReducedTwoForm
open Ch24ActualFirstLevelOrbitChart Ch24NativeNormalResidualDual Ch24ActualFirstOrbitHausdorff
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas
open Ch24ActualSecondWindowLevelForm Ch24ActualSecondWindowOrbitVertical Ch24NativeCompactFreeBasicTwoForm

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

/-- Construct the pointwise tensor, not just the assertion that some
smooth tensor exists. As before, no globally smooth choice is used. -/
def actualSecondWindowReducedTwoForm :
    letI := AQ₂
    Form F₂ Q₂ 2 := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact nativeCompactFreeReducedTwoForm δ hf Ω

local notation "eta₂" => actualSecondWindowReducedTwoForm ψ w μ hm N e hN hψ
local notation "hor" => actual_secondWindowOrbitProjection_radical_eq_vertical ψ w μ hm N e hN hψ

private theorem actual_secondWindowTwoForm_horizontal (p : P) (u : K₂) :
    letI := A₂
    letI := AQ₂
    let J : K₂ →L[ℝ] F₂ := mfderiv IK₂ IF₂ q₂ p
    J u = 0 → ∀ v : K₂, Ω p ![u,v] = 0 := by
  letI := A₂
  letI := AQ₂
  dsimp only
  intro hu
  have hr := hor p
  have hm : u ∈ {x : K₂ | ∀ v : K₂, Form.eval₂ Ω p x v = 0} := hr.symm ▸ hu
  exact hm

theorem actual_secondWindowReducedTwoForm_on_tangent_lifts
    (p : P) (y : Q₂) (hy : q₂ p = y) (U V : F₂) (u v : K₂) :
    letI := A₂
    letI := AQ₂
    let d : K₂ →L[ℝ] F₂ := mfderiv IK₂ IF₂ q₂ p
    d u = U → d v = V → eta₂ y ![U,V] = Ω p ![u,v] := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  have hb : NativeCompactFreeTwoFormBasic δ hf Ω :=
    ⟨actual_secondWindowLevel_form_invariant ψ w μ hm N e hN hψ,
      actual_secondWindowTwoForm_horizontal ψ w μ hm N e hN hψ⟩
  exact native_compactFreeReducedTwoForm_on_tangent_lifts δ hf Ω hb p y hy U V u v

/-- The exact second reduced-form equation, for literally q₂. -/
theorem actual_secondWindowReducedTwoForm_pullback :
    letI := A₂
    letI := AQ₂
    Form.pullback q₂ eta₂ = Ω := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  have hb : NativeCompactFreeTwoFormBasic δ hf Ω :=
    ⟨actual_secondWindowLevel_form_invariant ψ w μ hm N e hN hψ,
      actual_secondWindowTwoForm_horizontal ψ w μ hm N e hN hψ⟩
  exact native_compactFreeReducedTwoForm_pullback δ hf Ω hb

theorem actual_secondWindowReducedTwoForm_pullback_injective :
    letI := A₂
    letI := AQ₂
    Injective (Form.pullback q₂ : Form F₂ Q₂ 2 → Form K₂ P 2) := by
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  exact native_compactFreeOrbit_pullback_twoForms_injective δ hf

theorem actual_secondWindowReducedTwoForm_existsUnique :
    letI := A₂
    letI := AQ₂
    ∃! A : Form F₂ Q₂ 2, Form.pullback q₂ A = Ω := by
  letI := A₂
  letI := AQ₂
  have h := actual_secondWindowReducedTwoForm_pullback ψ w μ hm N e hN hψ
  exact ⟨eta₂,h,fun A hA ↦ (actual_secondWindowReducedTwoForm_pullback_injective ψ w μ hm N e hN hψ) (hA.trans h.symm)⟩

#print axioms actualSecondWindowReducedTwoForm
#print axioms actual_secondWindowReducedTwoForm_on_tangent_lifts
#print axioms actual_secondWindowReducedTwoForm_pullback
#print axioms actual_secondWindowReducedTwoForm_pullback_injective
#print axioms actual_secondWindowReducedTwoForm_existsUnique
end CannasHarness.Smooth.Ch24ActualSecondWindowReducedTwoForm

import CannasHarness.Chapter29LiteralBookWPhysicalSignedSquareClock
import CannasHarness.Chapter29LiteralBookSphereAffinePoleObstruction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 820000
noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
namespace RawChapter29LiteralBookPhysicalCrossSupportSqrt
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet
open CannasHarness.Chapter29LiteralBookWPhysicalSignedSquareClock
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereAffinePoleObstruction

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

section Physical
variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "U" => bookWPhysicalCrossWindow normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows
local notation "X" => bookWSignedSquareRaw normal bound rows
local notation "S" => bookWSignedSquareLevel normal bound rows

theorem raw_exact_original_scale (hβ : Surjective β) (q₀ q₁ : P)
    (i : ↥rows) (hi : q₀.val (n i) = bound i.val) (w : Z) (t : ℝ) (ht : 0 ≤ t)
    (hw : μ hβ (πw w) = (1-t) • q₀.val + t • q₁.val) :
    ‖w.val i‖ = Real.sqrt ((bound i.val - q₁.val (n i)) / Real.pi) * Real.sqrt t :=
  bookWPhysicalOpenedSlot_norm normal bound rows hβ q₀ q₁ i hi w t ht hw

theorem raw_phase_independent_one_sided_failure (hβ : Surjective β) (q₀ q₁ : P)
    (i : ↥rows) (hi : q₀.val (n i) = bound i.val) (hj : q₁.val (n i) < bound i.val)
    (γ : ℝ → Z) {ε : ℝ} (hε : 0 < ε)
    (hγ : ∀ t ∈ Icc 0 ε, μ hβ (πw (γ t)) = (1-t) • q₀.val + t • q₁.val) :
    ¬ DifferentiableWithinAt ℝ (fun t => (γ t).val i) (Icc 0 ε) 0 :=
  bookWPhysicalOpenedSlot_not_differentiableWithin normal bound rows hβ q₀ q₁ i hi hj γ hε hγ

theorem raw_same_quotient_motion_cannot_have_ambient_jet
    (hβ : Surjective β) (q₀ : P) (x : U hβ q₀)
    (i : ↥rows) (hi : q₀.val (n i) = bound i.val) (hj : μ hβ x.val (n i) < bound i.val)
    (γ : ℝ → Z) (hγ : ∀ (t : ℝ) (ht : t ∈ Icc 0 1), πw (γ t) = (Fq hβ q₀ ⟨t,ht⟩ x).val) :
    ¬ DifferentiableWithinAt ℝ (fun t => (γ t).val) (Icc 0 1) 0 :=
  bookWPhysicalCrossMotion_no_differentiable_ambient_lift normal bound rows hβ q₀ x i hi hj γ hγ

theorem raw_actual_square_clock_negative_and_positive_smooth
    (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) (i : ↥rows)
    (hi : q₀.val (n i) = bound i.val) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (X hβ q₀ w) t ∧
      (S hβ q₀ w t ht).val i = (t : ℂ) * w.val.val i ∧
      μ hβ (πw (S hβ q₀ w t ht)) = (1-t^2) • q₀.val + t^2 • (μ hβ (πw w.val)) :=
  ⟨bookWSignedSquareRaw_contDiffAt normal bound rows hβ q₀ w t ht,
    bookWSignedSquareRaw_active normal bound rows hβ q₀ w i hi t,
    bookWSignedSquareLevel_moment normal bound rows hβ q₀ w t ht⟩

theorem raw_square_clock_agrees_on_real_nonnegative_half
    (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) (t : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hp : 0 ≤ t) :
    S hβ q₀ w t ht = bookWPhysicalCrossInOriginalLevel normal bound rows hβ q₀
      ⟨t^2,sq_nonneg _,(sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)⟩ w :=
  bookWSignedSquareLevel_nonnegative_eq normal bound rows hβ q₀ w t ht hp
end Physical

theorem raw_north_native_failure (γ : ℝ → BookRoundSphere) (ε : ℝ) (hε : 0 < ε)
    (hγ : ∀ t ∈ Icc 0 ε, bookSphereHeight (γ t) = 1+t*(-1)) :
    ¬ MDifferentiableWithinAt I₁ I₂ γ (Icc 0 ε) 0 :=
  bookSphereAffineHeight_no_native_right_derivative γ (Or.inl rfl) (by norm_num) hε hγ

theorem raw_south_native_failure (γ : ℝ → BookRoundSphere) (ε : ℝ) (hε : 0 < ε)
    (hγ : ∀ t ∈ Icc 0 ε, bookSphereHeight (γ t) = -1+t*1) :
    ¬ MDifferentiableWithinAt I₁ I₂ γ (Icc 0 ε) 0 :=
  bookSphereAffineHeight_no_native_right_derivative γ (Or.inr rfl) (by norm_num) hε hγ

theorem raw_true_spoke_from_north_to_equator (u : BookUnitPhase) :
    let b : BookHeight := ⟨0,by constructor <;> norm_num⟩
    Continuous (bookSpherePoleAffineSpoke false b u) ∧
      bookSpherePoleAffineSpoke false b u bookWCrossSupportClockZero = bookNorthSpherePole ∧
      bookSphereHeight (bookSpherePoleAffineSpoke false b u bookWCrossSupportClockOne) = 0 ∧
      (∀ γ : ℝ → BookRoundSphere,
        (∀ (s : ℝ) (hs : s ∈ Icc 0 1), γ s = bookSpherePoleAffineSpoke false b u ⟨s,hs⟩) →
          ¬ MDifferentiableWithinAt I₁ I₂ γ (Icc 0 1) 0) := by
  intro b
  refine ⟨bookSpherePoleAffineSpoke_continuous false b u,
    bookSpherePoleAffineSpoke_start false b u,?_,?_⟩
  · rw [bookSpherePoleAffineSpoke_moment]
    change (1-(1 : ℝ))*1+1*0 = 0
    ring
  · intro γ hγ
    exact bookSpherePoleAffineSpoke_no_native_right_extension false b u (by
      change (0 : ℝ) ≠ 1
      norm_num) γ hγ

#print axioms raw_exact_original_scale
#print axioms raw_phase_independent_one_sided_failure
#print axioms raw_same_quotient_motion_cannot_have_ambient_jet
#print axioms raw_actual_square_clock_negative_and_positive_smooth
#print axioms raw_square_clock_agrees_on_real_nonnegative_half
#print axioms raw_north_native_failure
#print axioms raw_south_native_failure
#print axioms raw_true_spoke_from_north_to_equator
end RawChapter29LiteralBookPhysicalCrossSupportSqrt

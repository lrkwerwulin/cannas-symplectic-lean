import CannasHarness.Chapter04ArcLength
import CannasHarness.Chapter04ConstantSpeed
import CannasHarness.Chapter04MetricSpeed
import Mathlib.Topology.Order.IntermediateValue

/-! Cannas da Silva, Homework 4 item 1, printed p.27 / PDF35:b005.
The two clauses are true arc-length invariance and regular-curve
constant-speed reparametrization. Items 2 and 3 are not part of this
module. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04ConstantSpeed
open CannasHarness.Smooth.Ch04MetricSpeed

namespace CannasHarness.Smooth.Ch04HW1

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- A differentiable bijective reparametrization of closed intervals
has either orientation. The orientation need not be assumed as extra
data, and the original curve need not be regular. -/
theorem length_invariant_under_reparametrization (g : RiemannianMetric E M)
    (gamma : ℝ → M) (tau : ℝ → ℝ) {a b c d : ℝ} (hcd : c < d)
    (hgamma : MDifferentiableOn IReal IBase gamma (Icc a b))
    (hTau : DifferentiableOn ℝ tau (Icc c d))
    (hBij : BijOn tau (Icc c d) (Icc a b)) :
    intervalArcLength g (gamma ∘ tau) c d = intervalArcLength g gamma a b := by
  have hC := hTau.continuousOn
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
  have hd : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hcd.le hC hBij.2.1 with hN | hN
  · have hm := hN.monotoneOn
    have hi := hC.image_Icc_of_monotoneOn hcd.le hm
    obtain ⟨hA,hB⟩ := (Icc_eq_Icc_iff (hm hc hd hcd.le)).mp (hi.symm.trans hBij.image_eq)
    have hg : MDifferentiableOn IReal IBase gamma (Icc (tau c) (tau d)) := by
      rw [hA,hB]
      exact hgamma
    simpa only [hA,hB] using intervalArcLength_comp_monotone g gamma tau hcd hm hTau hg
  · have hm := hN.antitoneOn
    have hi := hC.image_Icc_of_antitoneOn hcd.le hm
    obtain ⟨hA,hB⟩ := (Icc_eq_Icc_iff (hm hc hd hcd.le)).mp (hi.symm.trans hBij.image_eq)
    have hg : MDifferentiableOn IReal IBase gamma (Icc (tau d) (tau c)) := by
      rw [hA,hB]
      exact hgamma
    simpa only [hA,hB] using intervalArcLength_comp_antitone g gamma tau hcd hm hTau hg

/-- All of Homework 4 item 1 for a smooth Riemannian manifold in the
book's finite-dimensional Hausdorff convention. The second result
requires literally nowhere vanishing velocity, not a separately
supplied smooth speed profile. -/
theorem homework_4_1_verified [IsManifold IBase ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] (g : SmoothRiemannianMetric E M)
    (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hgamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b)) :
    (∀ tau : ℝ → ℝ, ∀ {c d : ℝ}, c < d →
      DifferentiableOn ℝ tau (Icc c d) → BijOn tau (Icc c d) (Icc a b) →
      intervalArcLength g.metric (gamma ∘ tau) c d = intervalArcLength g.metric gamma a b) ∧
    ((∀ t ∈ Icc a b, intervalVelocity (E := E) gamma a b t ≠ 0) →
      ∃ tau : ℝ → ℝ,
        StrictMonoOn tau (Icc a b) ∧ BijOn tau (Icc a b) (Icc a b) ∧
        tau a = a ∧ tau b = b ∧ ContDiffOn ℝ ∞ tau (Icc a b) ∧
        ContMDiffOn IReal IBase ∞ (gamma ∘ tau) (Icc a b) ∧
        intervalArcLength g.metric (gamma ∘ tau) a b = intervalArcLength g.metric gamma a b ∧
        ∀ t ∈ Icc a b,
          intervalSpeed g.metric (gamma ∘ tau) a b t = intervalArcLength g.metric gamma a b / (b - a)) := by
  constructor
  · intro tau c d hcd hτ hBij
    exact length_invariant_under_reparametrization g.metric gamma tau hcd
      (hgamma.mdifferentiableOn (by simp)) hτ hBij
  · intro hreg
    have hspeed := intervalSpeed_smooth g gamma hab hgamma hreg
    obtain ⟨tau,hN,hMap,hA,hB,hSmooth,hCurve,hLength,hConstant⟩ :=
      exists_constantSpeed_reparametrization_of_smoothSpeed g.metric gamma hab hgamma hreg hspeed
    have hImage := hSmooth.continuousOn.image_Icc_of_monotoneOn hab.le hN.monotoneOn
    rw [hA,hB] at hImage
    have hSurj : SurjOn tau (Icc a b) (Icc a b) := hImage.ge
    exact ⟨tau,hN,⟨hMap,hN.injOn,hSurj⟩,hA,hB,hSmooth,hCurve,hLength,hConstant⟩

end CannasHarness.Smooth.Ch04HW1

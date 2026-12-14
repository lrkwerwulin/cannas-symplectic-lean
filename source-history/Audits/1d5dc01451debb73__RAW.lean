import CannasHarness.Chapter23ActualCircleLocalTimeLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Literal ordinary period (2π), the actual zero level and orbit
projection of two genuine charts at the same representative; the
real lift is actually read from the first ambient chart. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleLocalTimeLiftRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleLocalReducedSmooth
  Ch23CircleLocalTimeLift

local notation "P" => (2 * Real.pi)

theorem literal_two_pi_actual_local_section_transition
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s₁ s₂ : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u₁ u₂ p : Fin 4 → ℝ) (hp : μ p = 0)
    (h₁ : AdaptedLocalResult flow s₁ μ u₁ p) (h₂ : AdaptedLocalResult flow s₂ μ u₂ p)
    (κ₁ κ₂ : OpenPartialHomeomorph
      (Quotient (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}))
       (Fin 2 → ℝ))
    (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (hs : s₁ 0 = p) (hsc : ContinuousAt s₁ 0)
    (hId : (fun x : Fin 4 → ℝ ↦ flow (0,x)) =ᶠ[𝓝 p] id)
    (hκs : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0})
        (s₀ y)) ∈ κ₁.source ∧ κ₁ (Quotient.mk
          (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦
      (((Multiplicative.ofAdd (z.1 : AddCircle P)) • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s₁ z.2))
    (hRight₂ : ∀ᶠ η : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0})
        (levelSection μ flow s₂ u₂ p hp h₂ η)) ∈ κ₂.source ∧
      κ₂ (Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0})
        (levelSection μ flow s₂ u₂ p hp h₂ η)) = η)
    (hT : ContDiffAt ℝ ∞ (κ₁.symm.trans κ₂)
      (κ₁ (Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0})
        ⟨p,hp⟩)))
    (hFree : ∀ η : Fin 2 → ℝ, ∀ g : Multiplicative (AddCircle P),
      g • levelSection μ flow s₁ u₁ p hp h₁ η = levelSection μ flow s₁ u₁ p hp h₁ η → g = 1) :
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel (Multiplicative (AddCircle P)) Z) :=
      Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) Z)
    let T := κ₁.symm.trans κ₂
    let c₀ : Fin 2 → ℝ := κ₁ (q₀ ⟨p,hp⟩)
    let τ : (Fin 2 → ℝ) → ℝ := fun y ↦ (h₁.c (h₂.c.symm (0,(0,T y)))).1
    ContDiffAt ℝ ∞ τ c₀ ∧ ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ c₀ ∈ U ∧ U ⊆ T.source ∧
      ∀ y ∈ U,
        levelSection μ flow s₂ u₂ p hp h₂ (T y) =
          (Multiplicative.ofAdd (τ y : AddCircle P)) • levelSection μ flow s₁ u₁ p hp h₁ y ∧
        ∀ r : ℝ,
          levelSection μ flow s₂ u₂ p hp h₂ (T y) =
            (Multiplicative.ofAdd (r : AddCircle P)) • levelSection μ flow s₁ u₁ p hp h₁ y ↔
          ∃ n : ℤ, r-τ y = n • (2 * Real.pi) := by
  obtain ⟨V,hOpen,hP,hLocal⟩ := exists_actual_time_neighborhood P μ flow s₁ u₁ p hp h₁
    κ₁ s₀ hs hsc hId hκs hAct
  exact actual_local_overlap_time_lift P μ flow s₁ u₁ p hp h₁ s₂ u₂ p hp h₂
    κ₁ κ₂ V hOpen hP hLocal hRight₂ h₁.smooth_here hT hFree

#print axioms literal_two_pi_actual_local_section_transition
end CannasHarness.Ch23CircleLocalTimeLiftRAW

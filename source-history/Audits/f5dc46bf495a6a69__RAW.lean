import CannasHarness.Chapter23ActualCircleBundleCocycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Literal period 2π, the same μ⁻¹(0), quotient by the actual
free radian action, and actual open chart restrictions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleCocycleRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleLocalReducedSmooth
  Ch23CircleLocalTimeLift Ch23CircleBundleCocycle Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2 * Real.pi)

theorem literal_radian_three_charts_same_orbit_and_fiber
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}]
    (A B C : RestrictedSection P μ) (y : Fin 2 → ℝ)
    (hyAB : y ∈ (A.chart.symm.trans B.chart).source ∧
      y ∈ A.domain ∧ B.chart (A.chart.symm y) ∈ B.domain)
    (hyAC : y ∈ (A.chart.symm.trans C.chart).source ∧
      y ∈ A.domain ∧ C.chart (A.chart.symm y) ∈ C.domain)
    (hyBC : B.chart (A.chart.symm y) ∈ (B.chart.symm.trans C.chart).source ∧
      B.chart (A.chart.symm y) ∈ B.domain ∧
      C.chart (B.chart.symm (B.chart (A.chart.symm y))) ∈ C.domain)
    (hf : ∀ g : Multiplicative (AddCircle P), g • A.representative y = A.representative y → g = 1)
    (h : AddCircle (2 * Real.pi)) :
    IsOpen (tripleOverlap A B C) ∧
    C.chart (B.chart.symm (B.chart (A.chart.symm y))) = C.chart (A.chart.symm y) ∧
    phase B C (B.chart (A.chart.symm y)) + phase A B y = phase A C y ∧
    (Multiplicative.ofAdd (h - phase A B y) : Multiplicative (AddCircle P)) •
      B.representative (B.chart (A.chart.symm y)) =
      (Multiplicative.ofAdd h : Multiplicative (AddCircle P)) • A.representative y := by
  have hy : y ∈ tripleOverlap A B C := ⟨hyAB,hyAC,hyBC⟩
  obtain ⟨hc,hphase⟩ := actual_bundle_triple_cocycle A B C hy hf
  exact ⟨tripleOverlap_open A B C,hc,hphase,actual_bundle_switch_fiber_coordinate A B hyAB h⟩

theorem literal_radian_actual_adapted_phase
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}]
    (A B : RestrictedSection P μ)
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s₁ s₂ : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u₁ u₂ p : Fin 4 → ℝ) (hp : μ p = 0)
    (c₁ : AdaptedLocalResult flow s₁ μ u₁ p) (c₂ : AdaptedLocalResult flow s₂ μ u₂ p)
    (hRep₁ : A.representative = levelSection μ flow s₁ u₁ p hp c₁)
    (hRep₂ : B.representative = levelSection μ flow s₂ u₂ p hp c₂)
    (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (hs : s₁ 0 = p) (hsc : ContinuousAt s₁ 0)
    (hId : (fun x : Fin 4 → ℝ ↦ flow (0,x)) =ᶠ[𝓝 p] id)
    (hRight : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      q (G := Multiplicative (AddCircle P)) μ (s₀ y) ∈ A.chart.source ∧
      A.chart (q (G := Multiplicative (AddCircle P)) μ (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦
      (((Multiplicative.ofAdd (z.1 : AddCircle P)) • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s₁ z.2))
    (hDom₁ : A.chart (q (G := Multiplicative (AddCircle P)) μ ⟨p,hp⟩) ∈ A.domain)
    (hDom₂ : (0 : Fin 2 → ℝ) ∈ B.domain)
    (hT : ContDiffAt ℝ ∞ (A.chart.symm.trans B.chart)
      (A.chart (q (G := Multiplicative (AddCircle P)) μ ⟨p,hp⟩)))
    (hf : ∀ y : Fin 2 → ℝ, ∀ g : Multiplicative (AddCircle P),
      g • A.representative y = A.representative y → g = 1)
    (hP : 0 < 2 * Real.pi) :
    letI := actualAddCircleChartedSpace (2 * Real.pi) hP
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel (Multiplicative (AddCircle P)) Z) :=
      Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle P)) Z)
    let c₀ : Fin 2 → ℝ := A.chart (q₀ ⟨p,hp⟩)
    ContMDiffAt 𝓘(ℝ,Fin 2 → ℝ) 𝓘(ℝ,ℝ) ∞ (phase A B) c₀ ∧
    phase A B =ᶠ[𝓝 c₀] fun y ↦
      ((c₁.c (c₂.c.symm (0,(0,B.chart (A.chart.symm y))))).1 : AddCircle (2 * Real.pi)) := by
  obtain ⟨V,ho,hi,hv⟩ := exists_actual_time_neighborhood P μ flow s₁ u₁ p hp c₁
    A.chart s₀ hs hsc hId hRight hAct
  rw [← hRep₁] at hv
  exact actual_adapted_phase_smooth A B flow s₁ s₂ u₁ p u₂ p hp hp c₁ c₂ hRep₁ hRep₂
    V ho hi hv hDom₁ hDom₂ c₁.smooth_here hT hf hP

#print axioms literal_radian_three_charts_same_orbit_and_fiber
#print axioms literal_radian_actual_adapted_phase
end CannasHarness.Ch23CircleBundleCocycleRAW

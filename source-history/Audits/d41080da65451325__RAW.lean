import CannasHarness.Chapter23ActualCircleLocalReducedSmooth

/-! Check the original zero-level carrier, its original orbit map,
actual section, and full alternating two-form valued smoothness. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleLocalReducedSmoothRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
  Ch23CircleSameCoordinateCharts Ch23CircleLocalReducedSmooth Ch23CircleFourCoordinateReduction

theorem literal_smooth_same_section_chart_two_form
    {G : Type} [Group G] (μ : (Fin 4 → ℝ) → ℝ)
    [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u p : Fin 4 → ℝ) (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)
    (γ : ℝ → G) (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (κ : OpenPartialHomeomorph
      (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})) (Fin 2 → ℝ))
    (hκs : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) ∈ κ.source ∧
      κ (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦ ((γ z.1 • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
    (w : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : ContDiffAt ℝ ∞ w p) :
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel G Z) := Quotient.mk (MulAction.orbitRel G Z)
    let σ₀ : (Fin 2 → ℝ) → Z := fun y ↦
      (zeroChart μ flow s u p hp h).symm (levelReindex.symm (0,y))
    let σ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦ h.c.symm (0,(0,y))
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y ↦ (w (σ y)).compContinuousLinearMap (fderiv ℝ σ y)
    ((Subtype.val : Z → Fin 4 → ℝ) ∘ σ₀ =ᶠ[𝓝 0] σ) ∧
    (∀ᶠ y : Fin 2 → ℝ in 𝓝 0, q₀ (σ₀ y) ∈ κ.source ∧ κ (q₀ (σ₀ y)) = y) ∧
    ContDiffAt ℝ ∞ R 0 ∧
    ∀ y a b : Fin 2 → ℝ,
      R y ![a,b] = R y ![![1,0],![0,1]] * (a 0 * b 1 - a 1 * b 0) := by
  dsimp only
  refine ⟨levelSection_actual_ambient μ flow s u p hp h,
    levelSection_actual_right_inverse μ flow s u p hp h γ s₀ κ hκs hAct,
    localTransverseForm_smooth μ flow s u p h w hw, ?_⟩
  intro y a b
  have e0 : axis (0 : Fin 2) = ![1,0] := by funext j; fin_cases j <;> rfl
  have e1 : axis (1 : Fin 2) = ![0,1] := by funext j; fin_cases j <;> rfl
  have hh := localTransverseForm_literal_D μ flow s u p h w y a b
  unfold localD at hh
  rw [e0,e1] at hh
  exact hh

#print axioms literal_smooth_same_section_chart_two_form
end CannasHarness.Ch23CircleLocalReducedSmoothRAW

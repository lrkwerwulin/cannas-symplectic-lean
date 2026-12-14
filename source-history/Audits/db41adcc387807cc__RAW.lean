import CannasHarness.Chapter23ActualCircleVaryingReducedOverlap

/-! Original actual orbit carrier and actual two chart/section
transition: literal varying vertical derivative and alternating
form identity at every point of the supplied real open overlap. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleVaryingReducedOverlapRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleLocalReducedSmooth
  Ch23CircleVaryingReducedOverlap

theorem literal_original_overlap_vertical_term_and_two_form
    {G : Type} [Group G] (μ : (Fin 4 → ℝ) → ℝ)
    [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s₁ s₂ : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u₁ p₁ u₂ p₂ : Fin 4 → ℝ) (hp₁ : μ p₁ = 0) (hp₂ : μ p₂ = 0)
    (h₁ : AdaptedLocalResult flow s₁ μ u₁ p₁) (h₂ : AdaptedLocalResult flow s₂ μ u₂ p₂)
    (κ₁ κ₂ : OpenPartialHomeomorph
      (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})) (Fin 2 → ℝ))
    (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hUC : U ⊆ (κ₁.symm.trans κ₂).source)
    (τ : (Fin 2 → ℝ) → ℝ) (γ : ℝ → G)
    (w : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : ∀ y ∈ U, sectionEmbed y ∈ h₁.c.target ∧ sectionEmbed ((κ₁.symm.trans κ₂) y) ∈ h₂.c.target)
    (hQ₁ : ∀ y ∈ U,
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})
        (levelSection μ flow s₁ u₁ p₁ hp₁ h₁ y)) ∈ κ₁.source ∧
      κ₁ (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})
        (levelSection μ flow s₁ u₁ p₁ hp₁ h₁ y)) = y)
    (hMove : ∀ y ∈ U, levelSection μ flow s₂ u₂ p₂ hp₂ h₂ ((κ₁.symm.trans κ₂) y) =
      γ (τ y) • levelSection μ flow s₁ u₁ p₁ hp₁ h₁ y)
    (hActValue : ∀ y ∈ U,
      ((γ (τ y)) • levelSection μ flow s₁ u₁ p₁ hp₁ h₁ y : {x : Fin 4 → ℝ // μ x = 0}).val =
        flow (τ y,ambientSection μ flow s₁ u₁ p₁ h₁ y))
    (hs₁ : ∀ y ∈ U, ContDiffAt ℝ ∞ (ambientSection μ flow s₁ u₁ p₁ h₁) y)
    (hs₂ : ∀ y ∈ U, ContDiffAt ℝ ∞ (ambientSection μ flow s₂ u₂ p₂ h₂) ((κ₁.symm.trans κ₂) y))
    (hC : ∀ y ∈ U, ContDiffAt ℝ ∞ (κ₁.symm.trans κ₂) y)
    (hτ : ∀ y ∈ U, ContDiffAt ℝ ∞ τ y)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ flow (τ y,ambientSection μ flow s₁ u₁ p₁ h₁ y))
    (hact : ∀ y ∈ U, (fun r : ℝ ↦
      flow (r,ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y))) =ᶠ[𝓝 (0 : ℝ)]
      (fun r : ℝ ↦ flow (τ y+r,ambientSection μ flow s₁ u₁ p₁ h₁ y)))
    (hμ : ∀ y ∈ U, (fun x : (Fin 4 → ℝ) ↦ μ (flow (τ y,x))) =ᶠ[𝓝 (ambientSection μ flow s₁ u₁ p₁ h₁ y)] μ)
    (hmD : ∀ y ∈ U, DifferentiableAt ℝ μ (ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y)))
    (hInv : ∀ y ∈ U, (w (ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y))).compContinuousLinearMap
      (fderiv ℝ (fun x : (Fin 4 → ℝ) ↦ flow (τ y,x)) (ambientSection μ flow s₁ u₁ p₁ h₁ y)) =
        w (ambientSection μ flow s₁ u₁ p₁ h₁ y))
    (hHam : ∀ y ∈ U, ∀ a : Fin 4 → ℝ,
      w (ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y))
        ![fderiv ℝ (fun r : ℝ ↦ flow (r,ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y)))
          0 (1 : ℝ),a] = fderiv ℝ μ (ambientSection μ flow s₂ u₂ p₂ h₂ ((κ₁.symm.trans κ₂) y)) a) :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := κ₂ ∘ κ₁.symm
    let σ₁ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦ h₁.c.symm (0,(0,y))
    let σ₂ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦ h₂.c.symm (0,(0,y))
    ∀ y ∈ U,
      (∀ a : Fin 2 → ℝ, fderiv ℝ σ₂ (T y) (fderiv ℝ T y a) =
        fderiv ℝ (fun x : (Fin 4 → ℝ) ↦ flow (τ y,x)) (σ₁ y) (fderiv ℝ σ₁ y a) +
          fderiv ℝ τ y a • fderiv ℝ (fun r : ℝ ↦ flow (r,σ₂ (T y))) 0 (1 : ℝ)) ∧
      ∀ v : Fin 2 → (Fin 2 → ℝ),
        w (σ₁ y) (fun j ↦ fderiv ℝ σ₁ y (v j)) =
          w (σ₂ (T y)) (fun j ↦ fderiv ℝ σ₂ (T y) (fderiv ℝ T y (v j))) := by
  dsimp only
  intro y hy
  have hh := actual_varying_reduced_overlap μ flow s₁ s₂ u₁ p₁ u₂ p₂ hp₁ hp₂ h₁ h₂ κ₁ κ₂ U hU hUC
    τ γ w ht hQ₁ hMove hActValue hs₁ hs₂ hC hτ hf hact hμ hmD hInv hHam y hy
  refine ⟨hh.2.2.1, fun v ↦ ?_⟩
  exact congrArg (fun af : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ af v) hh.2.2.2

#print axioms literal_original_overlap_vertical_term_and_two_form
end CannasHarness.Ch23CircleVaryingReducedOverlapRAW

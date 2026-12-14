import CannasHarness.Chapter23ActualCircleAdaptedQuotientEta

/-! Literal actual zero subset, its own group orbit quotient, actual
orbit projection, and the two coordinate slots in the supplied chart. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology

namespace CannasHarness.Ch23CircleAdaptedQuotientEtaRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta

theorem literal_eta_slots_are_actual_quotient_pullback
    {G : Type} [Group G] (μ : (Fin 4 → ℝ) → ℝ) [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u p : Fin 4 → ℝ) (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)
    (γ : ℝ → G) (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (κ : OpenPartialHomeomorph
      (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})) (Fin 2 → ℝ))
    (hκs : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) ∈ κ.source ∧
      κ (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) = y)
    (hh : (fun z : ℝ × (Fin 2 → ℝ) ↦ ((γ z.1 • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2)) :
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel G Z) := Quotient.mk (MulAction.orbitRel G Z)
    ∀ᶠ x : Z in 𝓝 (⟨p,hp⟩ : Z),
      q₀ x ∈ κ.source ∧
      (h.c x.val).2.2 (0 : Fin 2) = κ (q₀ x) 0 ∧
      (h.c x.val).2.2 (1 : Fin 2) = κ (q₀ x) 1 := by
  dsimp only
  filter_upwards [actual_eta_is_original_quotient_coordinate μ flow s u p hp h γ s₀ κ hκs hh] with
    x hx
  exact ⟨hx.1, congrFun hx.2 0, congrFun hx.2 1⟩

#print axioms literal_eta_slots_are_actual_quotient_pullback

end CannasHarness.Ch23CircleAdaptedQuotientEtaRAW

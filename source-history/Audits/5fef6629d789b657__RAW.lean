import CannasHarness.Chapter23ActualCircleSameChartPullback

/-! Literal same-chart tangent pullback: true zero subtype, actual
orbit quotient, genuine ambient inverse, and both original maps. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology Manifold
open scoped Manifold

namespace CannasHarness.Ch23CircleSameChartPullbackRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleFourNativeTangent
  Ch23CircleSameCoordinateCharts Ch23CircleSameChartPullback

theorem literal_tangent_pullback_on_same_constructed_charts
    {G L F : Type} [Group G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    [ChartedSpace L {x : Fin 4 → ℝ // μ x = 0}]
    [ChartedSpace F (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}))]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u p : Fin 4 → ℝ) (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)
    (γ : ℝ → G) (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (κ : OpenPartialHomeomorph
      (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})) (Fin 2 → ℝ))
    (hs : s 0 = p)
    (hκs : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) ∈ κ.source ∧
      κ (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦ ((γ z.1 • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
    (hB : (zeroChart μ flow s u p hp h).MDifferentiable 𝓘(ℝ,L) 𝓘(ℝ,Fin 3 → ℝ))
    (hκ : κ.MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,Fin 2 → ℝ))
    (w : (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hham : ∀ v : Fin 4 → ℝ, w ![(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 4 → ℝ)
      (fun t : ℝ ↦ flow (t,p)) 0 : ℝ →L[ℝ] (Fin 4 → ℝ)) (1 : ℝ),v] =
      (mfderiv 𝓘(ℝ,Fin 4 → ℝ) 𝓘(ℝ,ℝ) μ p : (Fin 4 → ℝ) →L[ℝ] ℝ) v) :
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel G Z) := Quotient.mk (MulAction.orbitRel G Z)
    let z₀ : Z := ⟨p,hp⟩
    ∃ a : NativeAdaptedCircleFourAt (E := Fin 4 → ℝ) (L := L) (F := F) μ q₀ z₀,
      (∀ z, a.a z = h.c.symm (ambientReindex z)) ∧
      a.b = zeroChart μ flow s u p hp h ∧ a.c = κ ∧
      a.orbit = (fun t : ℝ ↦ flow (t,p)) ∧
      ∀ ξ : Fin 2 → L,
        w (fun j ↦ (mfderiv 𝓘(ℝ,L) 𝓘(ℝ,Fin 4 → ℝ) (Subtype.val : Z → Fin 4 → ℝ) z₀ :
          L →L[ℝ] (Fin 4 → ℝ)) (ξ j)) =
        (actualTransverseTangentTensor μ q₀ z₀ a w)
          (fun j ↦ (mfderiv 𝓘(ℝ,L) 𝓘(ℝ,F) q₀ z₀ : L →L[ℝ] F) (ξ j)) := by
  obtain ⟨a,ha,hb,hc,horb,ht⟩ :=
    actual_same_chart_tangent_pullback (G := G) (L := L) (F := F) μ flow s u p hp h γ s₀ κ hs hκs hAct hB hκ w hham
  refine ⟨a,ha,hb,hc,horb,fun ξ ↦ ?_⟩
  exact congrArg (fun T : L [⋀^Fin 2]→L[ℝ] ℝ ↦ T ξ) ht

#print axioms literal_tangent_pullback_on_same_constructed_charts
end CannasHarness.Ch23CircleSameChartPullbackRAW

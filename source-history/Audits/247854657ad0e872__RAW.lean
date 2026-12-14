import CannasHarness.Chapter23ActualCircleOpenReducedWindow

/-! Literal common actual quotient chart window: original center,
true section, stable signed determinant coefficient, zero radical,
and the stock three-alternation expression. -/
set_option autoImplicit false
set_option warningAsError true
open Function Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch23CircleOpenReducedWindowRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleSameCoordinateCharts
  Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent Ch23CircleLocalReducedSmooth
  Ch23CircleOpenReducedWindow

theorem literal_same_reduced_form_signed_window_and_top_alternation
    {G L F : Type} [Group G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : (Fin 4 → ℝ) → ℝ)
    [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    [ChartedSpace L {x : Fin 4 → ℝ // μ x = 0}]
    [ChartedSpace F (Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}))]
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u p : Fin 4 → ℝ) (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)
    (a : NativeAdaptedCircleFourAt (E := Fin 4 → ℝ) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})) ⟨p,hp⟩)
    (ha : ∀ z, a.a z = h.c.symm (ambientReindex z))
    (hb : a.b = zeroChart μ flow s u p hp h)
    (γ : ℝ → G) (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (hκs : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) ∈ a.c.source ∧
      a.c (Quotient.mk (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0}) (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦ ((γ z.1 • s₀ z.2 : {x : Fin 4 → ℝ // μ x = 0})).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
    (w : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : ContDiffAt ℝ ∞ w p)
    (hHam : ∀ v : Fin 4 → ℝ,
      w p ![(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 4 → ℝ) a.orbit 0 : ℝ →L[ℝ] (Fin 4 → ℝ)) (1 : ℝ),v] =
        (mfderiv 𝓘(ℝ,Fin 4 → ℝ) 𝓘(ℝ,ℝ) μ p : (Fin 4 → ℝ) →L[ℝ] ℝ) v)
    (hND : ∀ a : Fin 4 → ℝ, (∀ b : Fin 4 → ℝ, w p ![a,b] = 0) → a = 0) :
    let Z := {x : Fin 4 → ℝ // μ x = 0}
    let q₀ : Z → Quotient (MulAction.orbitRel G Z) := Quotient.mk (MulAction.orbitRel G Z)
    let σ₀ : (Fin 2 → ℝ) → Z := fun y ↦
      (zeroChart μ flow s u p hp h).symm (levelReindex.symm (0,y))
    let σ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦ h.c.symm (0,(0,y))
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y ↦ (w (σ y)).compContinuousLinearMap (fderiv ℝ σ y)
    let D : (Fin 2 → ℝ) → ℝ := fun y ↦ R y ![![1,0],![0,1]]
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) ε,
      (q₀ (σ₀ y) ∈ a.c.source ∧ a.c (q₀ (σ₀ y)) = y) ∧
      0 < D 0 * D y ∧ |D 0| / 2 < |D y| ∧
      (∀ v : Fin 2 → ℝ, (∀ z : Fin 2 → ℝ, R y ![v,z] = 0) → v = 0) ∧
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ R y) = 0 := by
  have hn := original_center_D_nonzero (G := G) (L := L) (F := F) μ flow s u p h w hp a ha hb hHam hND
  obtain ⟨ε,hε,hh⟩ := actual_same_quotient_reduced_window μ flow s u p h w hp γ s₀ a.c hκs hAct hw hn
  have e0 : axis (0 : Fin 2) = ![1,0] := by funext j; fin_cases j <;> rfl
  have e1 : axis (1 : Fin 2) = ![0,1] := by funext j; fin_cases j <;> rfl
  dsimp only
  refine ⟨ε,hε,fun y hy ↦ ?_⟩
  have ht := hh y hy
  unfold localD at ht
  rw [e0,e1] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,
    same_form_stock_three_alternation_zero μ flow s u p h w y⟩

#print axioms literal_same_reduced_form_signed_window_and_top_alternation
end CannasHarness.Ch23CircleOpenReducedWindowRAW

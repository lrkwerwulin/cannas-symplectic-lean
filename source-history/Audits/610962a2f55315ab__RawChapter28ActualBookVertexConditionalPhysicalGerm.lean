import CannasHarness.Chapter28ActualBookVertexConditionalPhysicalGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualOriginalChartPhysicalSaturation
open CannasHarness.Chapter28ActualBookVertexConditionalPhysicalGerm

theorem raw_original_only_one_chart_realizes_nearby_physical_cone {G M V : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : M → V) (hInv : ∀ (g : G) (s : M), μ (g • s) = μ s)
    (hμ : Continuous μ) (p : M)
    (c : OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) (Quotient.mk'' p))
    (hSingle : μ ⁻¹' {μ p} = {p}) :
    ∃ r > (0 : ℝ), r ≤ c.radius ∧
      (∀ x : M, μ x ∈ Metric.ball (μ p) r → (Quotient.mk'' x) ∈ c.source) ∧
      ∀ d ∈ Metric.ball (0 : V) r,
        (∃ x : M, μ x = μ p + d) ↔ d ∈ c.cone := by
  obtain ⟨r,hr,hrc,_,_,hAbsorb,hGerm⟩ :=
    actualOriginalMomentChart_oneSheet_physicalGerm μ hInv hμ p c hSingle
  refine ⟨r,hr,hrc,fun x hx ↦ hAbsorb hx,?_⟩
  intro d hd
  have hTarget : μ p+d ∈ Metric.ball (μ p) r := by
    simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hd
  have hDiff : μ p+d-μ p = d := add_sub_cancel_left _ _
  constructor
  · rintro ⟨x,hx⟩
    have h : μ p+d ∈ range μ ∩ Metric.ball (μ p) r := ⟨⟨x,hx⟩,hTarget⟩
    rw [hGerm] at h
    have hh : μ p + d - μ p ∈ c.cone := h.1
    rwa [hDiff] at hh
  · intro hc
    have hC : μ p+d-μ p ∈ c.cone := by
      rwa [hDiff]
    have h : μ p+d ∈ {y : V | y-μ p ∈ c.cone} ∩ Metric.ball (μ p) r :=
      ⟨hC,hTarget⟩
    rw [← hGerm] at h
    exact h.1

local notation "Dₙ" n => (Fin n → ℝ)
local notation "Vₙ" n => ActualBookUnitMoment n
local notation "Tₙ" n => ActualBookUnitTorus n

theorem raw_the_same_scalar_minimum_condition_gives_amplified_original_chart_ball
    {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (Dₙ n) (Tₙ n)] [LieGroup 𝓘(ℝ,Dₙ n) ∞ (Tₙ n)] [MulAction (Tₙ n) M]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → Vₙ n) (hInv : ∀ (g : Tₙ n) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vₙ n) ∞ μ) (hConv : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient (Tₙ n) M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : (Tₙ n)×M ↦ gp.1 • gp.2))
    (b : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ (p : M) (u : E), (∀ y : E, b p u y = 0) → u = 0)
    (hHam : ∀ (p : M) (X : Dₙ n) (u : E), b p
        ((show (Dₙ n) →L[ℝ] E from mfderiv 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E) (fun g : Tₙ n ↦ g • p) 1) X) u =
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (p : M) (hp : μ p ∈ originalRangeExtremePoints (range μ))
    (c : OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) (Quotient.mk'' p))
    (z : Fin n → ℤ)
    (hz : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p))
    (hConn : IsPreconnected {x : M | μ x (actualBookIntegralLieEmbedding n z) =
      μ p (actualBookIntegralLieEmbedding n z)}) :
    ∃ r > (0 : ℝ),
      Metric.ball (μ p) r ⊆ (μ '' {x : M | (Quotient.mk'' x) ∉ c.source})ᶜ ∧
      range μ ∩ Metric.ball (μ p) r =
        {y : Vₙ n | y-μ p ∈ c.cone} ∩ Metric.ball (μ p) r := by
  obtain ⟨r,hr,_,_,hOutside,_,hGerm⟩ :=
    actualBookVertex_scalarMinimum_preconnected_oneSheet_physicalGerm
      μ hInv hμ hConv w hAct b hND hHam p hp c z hz hConn
  exact ⟨r,hr,hOutside,hGerm⟩

#print axioms raw_original_only_one_chart_realizes_nearby_physical_cone
#print axioms raw_the_same_scalar_minimum_condition_gives_amplified_original_chart_ball

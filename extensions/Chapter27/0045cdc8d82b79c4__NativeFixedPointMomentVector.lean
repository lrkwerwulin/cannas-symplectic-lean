import CannasHarness.NativeFixedPointMoment

noncomputable section
open Set ContinuousLinearMap
open scoped Manifold Topology

namespace CannasHarness.NativeFixedPointMomentVector
open NativeUniformMoserNondegeneracy (Form)
open NativeFixedPointMoment (quadratic moment_on_chart)
open NativeChartOrbitRealization (coordinateWindow invariantSource chartOrbit chartOrbit_fixed)
open NativeStabilizerChartDerivative (chartOrbit_hasFDerivAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_center_preservation {M G : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [Group G] [MulAction G M] (p : M) (hfix : ∀ g : G, g • p = p)
    (ρ : G →* (E ≃L[ℝ] E))
    (hrep : ∀ g : G, (ρ g).toContinuousLinearMap =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M ↦ g • q) p))
    (ha : ∀ g : G, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M ↦ g • q) p)
    (B : E → Form E)
    (hp : ∀ g : G, ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ v w,
      B (chartOrbit (chartAt E p) (x,g))
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x v)
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x w) = B x v w) :
    ∀ g : G, ∀ v w,
      B (chartAt E p p) (ρ g v) (ρ g w) = B (chartAt E p p) v w := by
  have hwindow : chartAt E p p ∈ coordinateWindow (G := G) (chartAt E p) := by
    refine ⟨p, ?_, rfl⟩
    change ∀ g : G, g • p ∈ (chartAt E p).source
    intro g
    rw [hfix]
    exact mem_chart_source E p
  intro g v w
  have h := hp g⁻¹ _ hwindow v w
  rw [chartOrbit_fixed (chartAt E p) (mem_chart_source E p) hfix,
    (chartOrbit_hasFDerivAt p g⁻¹ (hfix (g⁻¹)⁻¹) (ha (g⁻¹)⁻¹)).fderiv,
    inv_inv, ← hrep] at h
  exact h

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- The vector, in the algebraic dual of the chosen generator space,
is the actual quadratic assignment in all directions on one ball. -/
def quadraticDual (ω : Form E) (A : L →ₗ[ℝ] (E →L[ℝ] E)) (x : E) : L →ₗ[ℝ] ℝ where
  toFun ξ := quadratic ω (A ξ) x
  map_add' ξ η := by simp [quadratic, mul_add]
  map_smul' r ξ := by simp [quadratic, mul_left_comm]

theorem simultaneous_moment_in_chart {G : Type*} [Group G]
    (g : OpenPartialHomeomorph E E) (Ψ : E → E) (ρ : G →* (E ≃L[ℝ] E))
    (γ : L → ℝ → G) (hγ0 : ∀ ξ, γ ξ 0 = 1)
    (A : L →ₗ[ℝ] (E →L[ℝ] E)) (X : L → E → E)
    (ω : Form E) (B : E → Form E) (μ : E → (L →ₗ[ℝ] ℝ)) (sgn : ℝ)
    (orbit : E → G → E)
    (h0 : (0 : E) ∈ g.source)
    (hreg : ∀ x ∈ g.source, DifferentiableAt ℝ Ψ x)
    (hr : ∀ ξ x, HasDerivAt (fun t => ρ (γ ξ t) x) (A ξ x) 0)
    (ho : ∀ ξ y, HasDerivAt (fun t => orbit y (γ ξ t)) (X ξ y) 0)
    (hs : ∀ v w, ω v w = -ω w v)
    (hinv : ∀ h : G, ∀ v w, ω (ρ h v) (ρ h w) = ω v w)
    (he : ∀ h : G, ∀ x ∈ g.source, Ψ (ρ h x) = orbit (Ψ x) h)
    (hp : ∀ x ∈ g.source, ∀ v w, B (Ψ x) (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) = ω v w)
    (hm : ∀ ξ x, x ∈ g.source → HasFDerivAt (fun y => μ y ξ)
      (sgn • B (Ψ x) (X ξ (Ψ x))) (Ψ x)) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball (0 : E) R ⊆ g.source ∧
      ∀ x ∈ Metric.ball (0 : E) R,
        μ (Ψ x) = μ (Ψ 0) + sgn • quadraticDual ω A x := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (g.open_source.mem_nhds h0)
  refine ⟨R,hR,hsub,fun x hx => ?_⟩
  apply LinearMap.ext
  intro ξ
  let r : ℝ → E →L[ℝ] E := fun t => (ρ (γ ξ t)).toContinuousLinearMap
  have h_r0 : r 0 = ContinuousLinearMap.id ℝ E := by
    change (ρ (γ ξ 0)).toContinuousLinearMap = _
    rw [hγ0, map_one]; rfl
  change μ (Ψ x) ξ = μ (Ψ 0) ξ + sgn * quadratic ω (A ξ) x
  exact moment_on_chart Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hR)
    Ψ r (fun y t => orbit y (γ ξ t)) (X ξ) (A ξ) ω B (fun y => μ y ξ) sgn h_r0
    (fun y hy => hreg y (hsub hy)) (hr ξ) (ho ξ)
    (fun y hy t => he (γ ξ t) y (hsub hy)) hs (fun t => hinv (γ ξ t))
    (fun y hy => hp y (hsub hy)) (fun y hy => hm ξ y (hsub hy)) x hx

end CannasHarness.NativeFixedPointMomentVector

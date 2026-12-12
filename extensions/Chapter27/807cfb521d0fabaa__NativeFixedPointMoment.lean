import CannasHarness.NativeHaarMoserComposition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology

namespace CannasHarness.NativeFixedPointMoment
open NativeUniformMoserNondegeneracy (Form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem infinitesimal_preservation (ω : Form E) (r : ℝ → E →L[ℝ] E)
    (r0 : r 0 = ContinuousLinearMap.id ℝ E) (A : E →L[ℝ] E)
    (hr : ∀ x, HasDerivAt (fun t => r t x) (A x) 0)
    (hω : ∀ t x y, ω (r t x) (r t y) = ω x y) (x y : E) :
    ω (A x) y + ω x (A y) = 0 := by
  have hx := ω.hasFDerivAt.comp_hasDerivAt 0 (hr x)
  have hxy := HasDerivAt.clm_apply hx (hr y)
  have hc : (fun t => ω (r t x) (r t y)) = fun _ : ℝ => ω x y := funext (fun t => hω t x y)
  change HasDerivAt (fun t => ω (r t x) (r t y)) _ 0 at hxy
  rw [hc] at hxy
  have h := hxy.unique (hasDerivAt_const (0 : ℝ) (ω x y))
  simpa [r0, Function.comp_def] using h

def quadratic (ω : Form E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  (1/2 : ℝ) * ω (A x) x

theorem hasFDerivAt_quadratic (ω : Form E) (A : E →L[ℝ] E)
    (hs : ∀ x y, ω x y = -ω y x)
    (hA : ∀ x y, ω (A x) y + ω x (A y) = 0) (x : E) :
    HasFDerivAt (quadratic ω A) (ω (A x)) x := by
  have h := ((ω.comp A).hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul (1/2 : ℝ)
  change HasFDerivAt (quadratic ω A) _ x at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  change (1/2 : ℝ) * (ω (A x) y + ω (A y) x) = ω (A x) y
  have he := hA x y
  rw [hs x (A y)] at he
  linarith

theorem orbit_derivative {U : Set E} (Ψ : E → E) (r : ℝ → E →L[ℝ] E)
    (orbit : E → ℝ → E) (X : E → E) (A : E →L[ℝ] E)
    (r0 : r 0 = ContinuousLinearMap.id ℝ E)
    (hΨ : ∀ x ∈ U, DifferentiableAt ℝ Ψ x)
    (hr : ∀ x, HasDerivAt (fun t => r t x) (A x) 0)
    (ho : ∀ z, HasDerivAt (orbit z) (X z) 0)
    (he : ∀ x ∈ U, ∀ t, Ψ (r t x) = orbit (Ψ x) t) {x : E} (hx : x ∈ U) :
    X (Ψ x) = fderiv ℝ Ψ x (A x) := by
  have hbase : r 0 x = x := by simp [r0]
  have hc := (hΨ x hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hr x) hbase.symm
  exact (ho _).unique (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => (he x hx t).symm)))

/-- In one actual symplectic equivariant chart the signed moment
component differs from its linear quadratic model by its central value. -/
theorem moment_on_chart {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : E) ∈ U)
    (Ψ : E → E) (r : ℝ → E →L[ℝ] E) (orbit : E → ℝ → E) (X : E → E)
    (A : E →L[ℝ] E) (ω : Form E) (B : E → Form E) (μ : E → ℝ) (sgn : ℝ)
    (r0 : r 0 = ContinuousLinearMap.id ℝ E)
    (hΨ : ∀ x ∈ U, DifferentiableAt ℝ Ψ x)
    (hr : ∀ x, HasDerivAt (fun t => r t x) (A x) 0)
    (ho : ∀ z, HasDerivAt (orbit z) (X z) 0)
    (he : ∀ x ∈ U, ∀ t, Ψ (r t x) = orbit (Ψ x) t)
    (hs : ∀ x y, ω x y = -ω y x)
    (hinv : ∀ t x y, ω (r t x) (r t y) = ω x y)
    (hp : ∀ x ∈ U, ∀ v w, B (Ψ x) (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) = ω v w)
    (hm : ∀ x ∈ U, HasFDerivAt μ (sgn • B (Ψ x) (X (Ψ x))) (Ψ x)) :
    ∀ x ∈ U, μ (Ψ x) = μ (Ψ 0) + sgn * quadratic ω A x := by
  have hsk := infinitesimal_preservation ω r r0 A hr hinv
  have hmD (x : E) (hx : x ∈ U) :
      HasFDerivAt (μ ∘ Ψ) (sgn • ω (A x)) x := by
    have h := (hm x hx).comp x (hΨ x hx).hasFDerivAt
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    change sgn * B (Ψ x) (X (Ψ x)) (fderiv ℝ Ψ x y) = sgn * ω (A x) y
    rw [orbit_derivative Ψ r orbit X A r0 hΨ hr ho he hx, hp x hx]
  let q : E → ℝ := fun x => μ (Ψ 0) + sgn * quadratic ω A x
  have hqD (x : E) : HasFDerivAt q (sgn • ω (A x)) x :=
    (((hasFDerivAt_quadratic ω A hs hsk x).const_mul sgn).const_add (μ (Ψ 0)))
  have eq := hconv.eqOn_of_fderivWithin_eq
    (fun x hx => (hmD x hx).differentiableAt.differentiableWithinAt)
    (fun x _ => (hqD x).differentiableAt.differentiableWithinAt)
    hU.uniqueDiffOn (fun x hx => by
      rw [(hmD x hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx),
        (hqD x).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx)])
    h0 (by simp [q, quadratic])
  exact fun x hx => eq hx

open NativeChartOrbitRealization (chartOrbit)
open scoped Manifold

/-- Apply the comparison on a small convex ball inside the actual
Haar--Moser domain. The ball need not itself be invariant: the
equivariance equality holds on the original invariant source. -/
theorem moment_in_haar_moser_chart {M G : Type*} [TopologicalSpace M] [Group G] [MulAction G M]
    (c : OpenPartialHomeomorph M E) (e g : OpenPartialHomeomorph E E) (z : E)
    (ρ : G →* E ≃L[ℝ] E) (γ : ℝ → G) (hγ0 : γ 0 = 1)
    (A : E →L[ℝ] E) (X : E → E) (ω : Form E) (B : E → Form E) (μ : E → ℝ) (sgn : ℝ)
    (h0 : (0 : E) ∈ g.source)
    (hr : ∀ x, HasDerivAt (fun t => ρ (γ t) x) (A x) 0)
    (ho : ∀ y, HasDerivAt (fun t => chartOrbit c (y,(γ t)⁻¹)) (X y) 0)
    (hs : ∀ v w, ω v w = -ω w v)
    (hinv : ∀ k : G, ∀ v w, ω (ρ k v) (ρ k w) = ω v w)
    (hreg : ContDiffOn ℝ 1 (fun x => e.symm (g x + z)) g.source)
    (he : ∀ k : G, ∀ x ∈ g.source,
      e.symm (g (ρ k x) + z) = chartOrbit c (e.symm (g x + z),k⁻¹))
    (hp : let Ψ : E → E := fun x => e.symm (g x + z)
      ∀ x ∈ g.source, ∀ v w, B (Ψ x) (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) = ω v w)
    (hm : ∀ x ∈ g.source, let y := e.symm (g x + z)
      HasFDerivAt μ (sgn • B y (X y)) y) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball (0 : E) R ⊆ g.source ∧
      ∀ x ∈ Metric.ball (0 : E) R,
        μ (e.symm (g x + z)) = μ (e.symm (g 0 + z)) + sgn * quadratic ω A x := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (g.open_source.mem_nhds h0)
  let r : ℝ → E →L[ℝ] E := fun t => (ρ (γ t)).toContinuousLinearMap
  have r0 : r 0 = ContinuousLinearMap.id ℝ E := by
    change (ρ (γ 0)).toContinuousLinearMap = _
    rw [hγ0, map_one]; rfl
  refine ⟨R,hR,hsub,moment_on_chart Metric.isOpen_ball (convex_ball _ _)
    (Metric.mem_ball_self hR) (fun x => e.symm (g x + z)) r
    (fun y t => chartOrbit c (y,(γ t)⁻¹)) X A ω B μ sgn r0 ?_ hr ho ?_ hs
    (fun t => hinv (γ t)) ?_ ?_⟩
  · exact fun x hx => (hreg.contDiffAt (g.open_source.mem_nhds (hsub hx))).differentiableAt_one
  · exact fun x hx t => he (γ t) x (hsub hx)
  · exact fun x hx => hp x (hsub hx)
  · exact fun x hx => hm x (hsub hx)

end CannasHarness.NativeFixedPointMoment

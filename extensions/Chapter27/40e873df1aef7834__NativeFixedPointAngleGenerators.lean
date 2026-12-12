import CannasHarness.NativeFixedPointMomentVector

noncomputable section
open Set ContinuousLinearMap

namespace CannasHarness.NativeFixedPointAngleGenerators
open NativeUniformMoserNondegeneracy (Form)
open NativeFixedPointMomentVector (quadraticDual simultaneous_moment_in_chart)

variable {E L G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G]

set_option maxHeartbeats 2000000 in
/-- Pointwise derivative of an angle-lifted linear action, derived from a
single operator-norm Fréchet derivative at the origin. -/
theorem linear_orbit_derivative (R : L → E →L[ℝ] E)
    (D : L →L[ℝ] (E →L[ℝ] E)) (hD : HasFDerivAt R D 0) (ξ : L) (x : E) :
    HasDerivAt (fun t : ℝ ↦ R (t • ξ) x) (D ξ x) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have hD' : HasFDerivAt R D ((0 : ℝ) • ξ) := by simpa using hD
  have hr : HasDerivAt (fun t : ℝ ↦ R (t • ξ)) (D ξ) 0 := hD'.comp_hasDerivAt 0 hline
  exact ((ContinuousLinearMap.apply ℝ E x).hasFDerivAt).comp_hasDerivAt 0 hr

/-- The nonlinear infinitesimal field is obtained from the same angle lift. -/
theorem nonlinear_orbit_derivative (f : L → E) (D : L →L[ℝ] E)
    (hD : HasFDerivAt f D 0) (ξ : L) :
    HasDerivAt (fun t : ℝ ↦ f (t • ξ)) (D ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have hD' : HasFDerivAt f D ((0 : ℝ) • ξ) := by simpa using hD
  exact hD'.comp_hasDerivAt 0 hline

/-- In the fixed-point result both generators now come from derivatives of
the actual actions of an additive angle cover, not separately chosen curves. -/
theorem moment_from_angle_derivatives
    (g : OpenPartialHomeomorph E E) (Ψ : E → E) (ρ : G →* (E ≃L[ℝ] E))
    (q : L →+ Additive G) (orbit : E → G → E)
    (A : L →L[ℝ] (E →L[ℝ] E)) (X : E → L →L[ℝ] E)
    (hA : HasFDerivAt (fun u ↦ (ρ (q u).toMul).toContinuousLinearMap) A 0)
    (hX : ∀ y, HasFDerivAt (fun u ↦ orbit y (q u).toMul) (X y) 0)
    (ω : Form E) (B : E → Form E) (μ : E → (L →ₗ[ℝ] ℝ)) (sgn : ℝ)
    (h0 : (0 : E) ∈ g.source)
    (hreg : ∀ x ∈ g.source, DifferentiableAt ℝ Ψ x)
    (hs : ∀ v w, ω v w = -ω w v)
    (hinv : ∀ h : G, ∀ v w, ω (ρ h v) (ρ h w) = ω v w)
    (he : ∀ h : G, ∀ x ∈ g.source, Ψ (ρ h x) = orbit (Ψ x) h)
    (hp : ∀ x ∈ g.source, ∀ v w, B (Ψ x) (fderiv ℝ Ψ x v) (fderiv ℝ Ψ x w) = ω v w)
    (hm : ∀ ξ x, x ∈ g.source → HasFDerivAt (fun y => μ y ξ)
      (sgn • B (Ψ x) (X (Ψ x) ξ)) (Ψ x)) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball (0 : E) R ⊆ g.source ∧
      ∀ x ∈ Metric.ball (0 : E) R,
        μ (Ψ x) = μ (Ψ 0) + sgn • quadraticDual ω A.toLinearMap x := by
  exact simultaneous_moment_in_chart g Ψ ρ (fun ξ t ↦ (q (t • ξ)).toMul)
    (fun ξ ↦ by rw [zero_smul, map_zero]; rfl) A.toLinearMap (fun ξ y ↦ X y ξ)
    ω B μ sgn orbit h0 hreg
    (linear_orbit_derivative _ A hA)
    (fun ξ y ↦ nonlinear_orbit_derivative _ _ (hX y) ξ)
    hs hinv he hp hm

end CannasHarness.NativeFixedPointAngleGenerators

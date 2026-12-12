import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! The necessary full-ambient hypothesis behind the original DH
density. Use the common kernel of all actual native orbit jets, not
an assumption of free action or a selected splitting of the group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch30ActualAffineSupport

section Scalar
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Native chart proof: a scalar with zero manifold differential
is locally constant. No non-native smooth path is supplied. -/
theorem actual_moment_scalar_zero_derivative_locally_constant (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f)
    (h : ∀ p,mfderiv IE IR f p=0) : IsLocallyConstant f := by
  apply ((IsLocallyConstant.tfae f).out 0 4).mpr
  intro p
  let e := chartAt E p
  have hp : p∈e.source := mem_chart_source E p
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  have he : e.MDifferentiable IE IE := mdifferentiable_chart (I:=IE) p
  let F : E→ℝ := f ∘ e.symm
  have hD (x : E) (hx : x∈Metric.ball (e p) ε) : MDifferentiableAt IE IR F x :=
    (hf.mdifferentiableAt (by simp)).comp x (he.mdifferentiableAt_symm (hBall hx))
  have hFd : DifferentiableOn ℝ F (Metric.ball (e p) ε) := fun x hx =>
    (mdifferentiableAt_iff_differentiableAt.mp (hD x hx)).differentiableWithinAt
  have hd0 (x : E) (hx : x∈Metric.ball (e p) ε) : fderiv ℝ F x=0 := by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (he.mdifferentiableAt_symm (hBall hx)),h (e.symm x),ContinuousLinearMap.zero_comp]
  have hc : EqOn F (fun _ : E => F (e p)) (Metric.ball (e p) ε) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball (e p) ε).isPreconnected hFd
      (differentiableOn_const _) (fun x hx => by simpa only [fderiv_fun_const,Pi.zero_apply] using hd0 x hx)
      (Metric.mem_ball_self hε) rfl
  refine ⟨e.source∩e ⁻¹' Metric.ball (e p) ε,
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,⟨hp,Metric.mem_ball_self hε⟩,?_⟩
  intro q hq
  simpa only [F,Function.comp_apply,e.left_inv hp,e.left_inv hq.1] using hc hq.2

end Scalar

variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D→L[ℝ]ℝ)

/-- All directions annihilated by every actual orbit differential. -/
def actualCommonInfinitesimalStabilizer (ψ : SmoothAction D G E M) : Submodule ℝ D :=
  ⨅ p : M,LinearMap.ker (show D→L[ℝ]E from mfderiv IG IE (fun g : G => ψ.action g p) 1).toLinearMap

theorem actual_mem_common_infinitesimal_stabilizer (ψ : SmoothAction D G E M) (X : D) :
    X∈actualCommonInfinitesimalStabilizer ψ ↔ ∀ p,ψ.fundamental X p=0 := by
  rw [actualCommonInfinitesimalStabilizer,Submodule.mem_iInf]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_moment_height_smooth (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ) (X : D) :
    ContMDiff IE IR ∞ (fun p => μ p X) :=
  (ContinuousLinearMap.apply ℝ ℝ X).contMDiff.comp hμ.smooth

theorem actual_moment_height_derivative_eval (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ) (X : D) (p : M) (v : E) :
    (show E→L[ℝ]ℝ from mfderiv IE IR (fun q => μ q X) p) v=
      ((show E→L[ℝ](D→L[ℝ]ℝ) from mfderiv IE ID μ p) v) X := by
  let A : (D→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have ha : ContMDiff ID IR ∞ A := A.contMDiff
  have hC := mfderiv_comp p (ha.mdifferentiableAt (by simp))
    (hμ.smooth.mdifferentiableAt (by simp))
  let L : E→L[ℝ](D→L[ℝ]ℝ) := mfderiv IE ID μ p
  change (show E→L[ℝ]ℝ from mfderiv IE IR (A ∘ μ) p)=
    (show (D→L[ℝ]ℝ)→L[ℝ]ℝ from mfderiv ID IR A (μ p)).comp L at hC
  rw [mfderiv_eq_fderiv,A.fderiv] at hC
  exact DFunLike.congr_fun hC v

variable [PreconnectedSpace M]

/-- Exact invisible-direction characterization for ALL actual
moment values, on a connected manifold. Disconnected components
must be tested separately. -/
theorem actual_common_infinitesimal_stabilizer_iff_constant_moment
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ) (X : D) (p₀ : M) :
    X∈actualCommonInfinitesimalStabilizer ψ ↔ ∀ p,μ p X=μ p₀ X := by
  rw [actual_mem_common_infinitesimal_stabilizer]
  constructor
  · intro h
    have h0 (p : M) : mfderiv IE IR (fun q => μ q X) p=0 := by
      apply ContinuousLinearMap.ext
      intro v
      calc
        _=Form.eval₂ w.form p (ψ.fundamental X p) v := hμ.hamiltonian X p v
        _=0 := by rw [h p]; exact (w.form p).map_coord_zero (i:=0) rfl
    have hh := actual_moment_scalar_zero_derivative_locally_constant _ (actual_moment_height_smooth ψ w μ hμ X) h0
    intro p
    exact hh.apply_eq_of_preconnectedSpace p p₀
  · intro h p
    apply w.isSymplectic.2.2 p (ψ.fundamental X p)
    intro v
    have ht := hμ.hamiltonian X p v
    rw [show (fun q => μ q X)=(fun _ => μ p₀ X) from funext h,mfderiv_const] at ht
    exact ht.symm

#print axioms actual_moment_scalar_zero_derivative_locally_constant
#print axioms actual_mem_common_infinitesimal_stabilizer
#print axioms actual_moment_height_derivative_eval
#print axioms actual_common_infinitesimal_stabilizer_iff_constant_moment
end CannasHarness.Smooth.Ch30ActualAffineSupport

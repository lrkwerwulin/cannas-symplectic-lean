import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! An actual chart metric determines its smooth geodesic spray.
All the coefficients are native Fréchet derivatives of the metric. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 36000

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Gram (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Covector E

structure IsSmoothChartMetric (U : Set E) (g : E → Gram E) : Prop where
  open_target : IsOpen U
  smooth : ContDiffOn ℝ ∞ g U
  symmetric : ∀ x ∈ U, ∀ v w, g x v w = g x w v
  positive : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v

variable {U : Set E} {g : E → Gram E}

theorem metricDerivative_symmetric (h : IsSmoothChartMetric U g)
    {x : E} (hx : x ∈ U) (d v w : E) :
    fderiv ℝ g x d v w = fderiv ℝ g x d w v := by
  let F : Gram E →L[ℝ] Gram E := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : F ∘ g =ᶠ[𝓝 x] g := by
    filter_upwards [h.open_target.mem_nhds hx] with y hy
    ext a b
    exact h.symmetric y hy b a
  have hd : DifferentiableAt ℝ g x :=
    (h.smooth.contDiffAt (h.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hFD : HasFDerivAt F F (g x) := F.hasFDerivAt
  have hD := (hFD.comp x hd.hasFDerivAt).fderiv
  rw [hEq.fderiv_eq] at hD
  exact congrArg (fun L : E →L[ℝ] Gram E => L d v w) hD

/-- The Christoffel symbol of the first kind, as a native covector. -/
def koszulCovector (g : E → Gram E) (x u v : E) : Covector E :=
  let d := fderiv ℝ g x
  (1/2 : ℝ) • (d u v + d v u - (d.flip u).flip v)

theorem koszulCovector_apply (g : E → Gram E) (x u v w : E) :
    koszulCovector g x u v w =
      (1/2 : ℝ) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) := by
  simp [koszulCovector]

/-- The Christoffel symbol of the second kind uses the actual inverse
of the metric, rather than a separate choice of connection. -/
def christoffel (g : E → Gram E) (x u v : E) : E :=
  (g x).inverse (koszulCovector g x u v)

theorem christoffel_zero (g : E → Gram E) (x : E) : christoffel g x 0 0 = 0 := by
  simp [christoffel, koszulCovector]

theorem christoffel_scale (g : E → Gram E) (x v : E) (s : ℝ) :
    christoffel g x (s • v) (s • v) = (s*s) • christoffel g x v v := by
  have hr : koszulCovector g x (s • v) (s • v) = (s*s) • koszulCovector g x v v := by
    ext w
    simp only [koszulCovector_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [christoffel,hr,map_smul]

section FiniteDimension
variable [FiniteDimensional ℝ E]

/-- Strict positivity proves invertibility of the exact Gram operator. -/
theorem chartGram_isInvertible (h : IsSmoothChartMetric U g) {x : E} (hx : x ∈ U) :
    (g x).IsInvertible := by
  let T : Module.Dual ℝ E ≃ₗ[ℝ] Covector E := LinearMap.toContinuousLinearMap
  let B : LinearMap.BilinForm ℝ E := T.symm.toLinearMap.comp (g x).toLinearMap
  have hB (v w : E) : B v w = g x v w := rfl
  have hn : B.Nondegenerate := by
    constructor
    · intro v hv
      by_contra hv0
      exact (ne_of_gt (h.positive x hx v hv0)) ((hB v v).symm.trans (hv v))
    · intro v hv
      by_contra hv0
      exact (ne_of_gt (h.positive x hx v hv0)) ((hB v v).symm.trans (hv v))
  refine ⟨((B.toDual hn).trans T).toContinuousLinearEquiv,?_⟩
  ext v w
  rfl

theorem christoffel_koszul (h : IsSmoothChartMetric U g) {x : E} (hx : x ∈ U) (u v w : E) :
    g x (christoffel g x u v) w =
      (1/2 : ℝ) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) := by
  have eq := (chartGram_isInvertible h hx).inverse_apply_eq.mp
    (rfl : (g x).inverse (koszulCovector g x u v) = christoffel g x u v)
  change koszulCovector g x u v = g x (christoffel g x u v) at eq
  rw [← eq, koszulCovector_apply]

/-- Coordinate metric compatibility, proved from the two Koszul identities. -/
theorem christoffel_metric (h : IsSmoothChartMetric U g) {x : E} (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w = g x (christoffel g x u v) w + g x v (christoffel g x u w) := by
  rw [h.symmetric x hx v,christoffel_koszul h hx,christoffel_koszul h hx,
    metricDerivative_symmetric h hx u w v, metricDerivative_symmetric h hx v u w,
    metricDerivative_symmetric h hx w u v]
  ring

/-- The actual (position, velocity) vector field giving the geodesic equation. -/
def spray (g : E → Gram E) (z : E × E) : E × E := (z.2, -christoffel g z.1 z.2 z.2)

theorem spray_smooth (h : IsSmoothChartMetric U g) :
    ContDiffOn ℝ ∞ (spray g) (U ×ˢ (univ : Set E)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V := U ×ˢ (univ : Set E)
  have hg : ContDiffOn ℝ ∞ (fun z : E × E => g z.1) V :=
    h.smooth.comp contDiffOn_fst (fun _ hz => hz.1)
  have hi : ContDiffOn ℝ ∞ (fun z : E × E => (g z.1).inverse) V := by
    intro z hz
    exact (chartGram_isInvertible h hz.1).contDiffAt_map_inverse.comp_contDiffWithinAt z (hg z hz)
  have hd₀ : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    h.smooth.fderiv_of_isOpen h.open_target (by simp)
  have hd : ContDiffOn ℝ ∞ (fun z : E × E => fderiv ℝ g z.1) V :=
    hd₀.comp contDiffOn_fst (fun _ hz => hz.1)
  have hf₁ : ContDiff ℝ ∞ (ContinuousLinearMap.flip : (E →L[ℝ] E →L[ℝ] Covector E) → _) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (Covector E)).toContinuousLinearEquiv.contDiff
  have hf₂ : ContDiff ℝ ∞ (ContinuousLinearMap.flip : Gram E → Gram E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff
  have hs₁ : ContDiffOn ℝ ∞ (fun z : E × E => fderiv ℝ g z.1 z.2 z.2) V :=
    (hd.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd
  have hs₂ : ContDiffOn ℝ ∞ (fun z : E × E => ((fderiv ℝ g z.1).flip z.2).flip z.2) V :=
    (hf₂.comp_contDiffOn ((hf₁.comp_contDiffOn hd).clm_apply contDiffOn_snd)).clm_apply contDiffOn_snd
  have hK : ContDiffOn ℝ ∞ (fun z : E × E => koszulCovector g z.1 z.2 z.2) V := by
    exact (contDiffOn_const (c := (1/2 : ℝ)) |>.smul ((hs₁.add hs₁).sub hs₂))
  exact contDiffOn_snd.prodMk (hi.clm_apply hK).neg

/-- Along the genuine geodesic ODE, the actual metric energy has zero derivative. -/
theorem spray_energy_derivative_zero (h : IsSmoothChartMetric U g)
    {z : ℝ → E × E} {t : ℝ} (hx : (z t).1 ∈ U)
    (hz : HasDerivAt z (spray g (z t)) t) :
    HasDerivAt (fun s => g (z s).1 (z s).2 (z s).2) 0 t := by
  let q : E := (z t).1
  let v : E := (z t).2
  let a : E := christoffel g q v v
  have hq : HasDerivAt (fun s => (z s).1) v t := hz.fst
  have hv : HasDerivAt (fun s => (z s).2) (-a) t := hz.snd
  have hg : HasFDerivAt g (fderiv ℝ g q) q :=
    ((h.smooth.contDiffAt (h.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hgf : HasDerivAt (fun s => g (z s).1) (fderiv ℝ g q v) t := hg.comp_hasDerivAt t hq
  have hgv : HasDerivAt (fun s => g (z s).1 (z s).2) (fderiv ℝ g q v v + g q (-a)) t :=
    hgf.clm_apply hv
  have hb : HasDerivAt (fun s => g (z s).1 (z s).2 (z s).2)
      ((fderiv ℝ g q v v + g q (-a)) v + g q v (-a)) t := hgv.clm_apply hv
  have hh : (fderiv ℝ g q v v + g q (-a)) v + g q v (-a) = 0 := by
    change q ∈ U at hx
    simp only [add_apply]
    rw [christoffel_metric h hx v v v]
    simp only [map_neg, neg_apply]
    abel
  rwa [hh] at hb

end FiniteDimension
#print axioms metricDerivative_symmetric
#print axioms koszulCovector_apply
#print axioms christoffel_scale
#print axioms chartGram_isInvertible
#print axioms christoffel_metric
#print axioms spray_smooth
#print axioms spray_energy_derivative_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates

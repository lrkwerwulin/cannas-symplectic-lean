import CannasHarness.Chapter06ActualNormalQuotientPatches
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Every actual source tangent of the embedded manifold is the
derivative of a curve in that same source. In a fixed ambient chart,
not necessarily centered at the chosen point, its velocity is
exactly the transported original differential of the immersion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

theorem original_immersed_curve_realizes_chart_velocity {i : X → M}
    (hi : ContMDiff IF IE ∞ i) (p : M) (x : X) (hx : i x ∈ (chartAt E p).source)
    (u : TangentSpace IF x) :
    ∃ γ : ℝ → X, γ 0 = x ∧ (∀ᶠ t in 𝓝 (0:ℝ), i (γ t) ∈ (chartAt E p).source) ∧
      HasDerivAt (extChartAt IE p ∘ i ∘ γ)
        ((actualTangentChart p (i x) hx) (mfderiv IF IE i x u)) 0 := by
  let c := extChartAt IF x
  let d := extChartAt IE p
  have hcS : x ∈ c.source := mem_extChartAt_source x
  have hcT : c x ∈ c.target := c.map_source hcS
  have hxS : i x ∈ d.source := (extChartAt_source IE p).symm ▸ hx
  let v := actualTangentChart x x (mem_chart_source F x) u
  let ℓ : ℝ → F := fun t => c x+t • v
  let f : F → E := d ∘ i ∘ c.symm
  let γ : ℝ → X := c.symm ∘ ℓ
  have hℓ : HasDerivAt ℓ v 0 := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const v
    exact (hasDerivAt_const_add_iff (c x)).2 hv
  have hℓ0 : ℓ 0 = c x := by simp [ℓ]
  have hγ0 : γ 0 = x := by
    change c.symm (ℓ 0) = _
    rw [hℓ0,c.left_inv hcS]
  have hc : ContMDiffAt IF IF ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm (I := IF) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hcT)
  have hd : ContMDiffAt IE IE ∞ d (i x) :=
    (contMDiffOn_extChartAt (I := IE) (x := p) (n := ∞)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hx)
  have hf : ContDiffAt ℝ ∞ f (c x) :=
    ((hd.comp (x := x) hi.contMDiffAt).comp_of_eq hc (c.left_inv hcS)).contDiffAt
  have hγCont : ContinuousAt γ 0 := hc.continuousAt.comp_of_eq hℓ.continuousAt hℓ0
  have hγin : ∀ᶠ t in 𝓝 (0:ℝ), i (γ t) ∈ (chartAt E p).source :=
    ((hi.continuous.continuousAt (x := x)).comp_of_eq hγCont hγ0).preimage_mem_nhds
      ((chartAt E p).open_source.mem_nhds (show (i ∘ γ) 0 ∈ (chartAt E p).source from by simpa only [Function.comp_apply,hγ0] using hx))
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hInter := chartDerivative_intertwines_actual i hi x p
    (show x ∈ derivativeChartPatch i x p from ⟨mem_chart_source F x,hx⟩) u
  have hD : fderiv ℝ f (c x) v = (actualTangentChart p (i x) hx) (mfderiv IF IE i x u) := hInter
  exact ⟨γ,hγ0,hγin,hD ▸ hh⟩

#print axioms original_immersed_curve_realizes_chart_velocity
end CannasHarness.Smooth.Ch06RiemannianCoordinates

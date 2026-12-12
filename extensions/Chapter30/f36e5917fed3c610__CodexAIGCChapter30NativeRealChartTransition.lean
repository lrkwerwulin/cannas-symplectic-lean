import CannasHarness.CodexAIGCChapter30NativeDeRhamChart

set_option warningAsError true
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Set Filter

namespace CannasHarness.Smooth.Ch15ChartNaturality

open Ch30CartanPrincipal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}

/-- The actual open chart change from the coordinates at p to those at q. -/
def chartTransition (p q : M) : OpenPartialHomeomorph E E :=
  (chartAt E p).symm.trans (chartAt E q)

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chartTransition_source (p q : M) :
    (chartTransition (E := E) p q).source =
      (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source :=
  OpenPartialHomeomorph.trans_source _ _

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chartTransition_mapsTo (p q : M) :
    MapsTo (chartTransition (E := E) p q) (chartTransition (E := E) p q).source
      (chartAt E q).target := by
  intro y hy
  rw [chartTransition_source] at hy
  exact (chartAt E q).map_source hy.2

private theorem chartForward_smoothAt (p : M) (x : M) (hx : x ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx

private theorem chartInverse_smoothAt (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm y :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy

theorem chartTransition_contDiffAt (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    ContDiffAt ℝ ∞ (chartTransition (E := E) p q) y := by
  rw [chartTransition_source] at hy
  exact ((chartForward_smoothAt q _ hy.2).comp y (chartInverse_smoothAt p y hy.1)).contDiffAt

theorem chartTransition_fderiv (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    fderiv ℝ (chartTransition (E := E) p q) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q) ((chartAt E p).symm y)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y) := by
  rw [chartTransition_source] at hy
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp y
    ((chartForward_smoothAt q _ hy.2).mdifferentiableAt (by simp))
    ((chartInverse_smoothAt p y hy.1).mdifferentiableAt (by simp))

theorem chartInverse_forwardDeriv (p : M) (x : M) (hx : x ∈ (chartAt E p).source) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p x)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) x) = ContinuousLinearMap.id ℝ E := by
  let e := chartAt E p
  let he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    ⟨fun x hx => ((chartForward_smoothAt p x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun y hy => ((chartInverse_smoothAt p y hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  exact he.symm_comp_deriv hx

/-- The actual real form's transition from one true coordinate chart
to another, as the coordinate pullback formula for the identity map. -/
theorem realForm_inChart_transition (α : Form E M k) (p q : M) (y : E)
    (hy : y ∈ (chartTransition (E := E) p q).source) :
    Form.inChart α p y =
      (Form.inChart α q (chartTransition (E := E) p q y)).compContinuousLinearMap
        (fderiv ℝ (chartTransition (E := E) p q) y) := by
  have h := nativeChart_pullback_point α (f := (id : M → M)) (p := p) (q := q)
    hy.1 hy.2 contMDiffAt_id
  have hid : Form.pullback (E := E) (id : M → M) α = α := by
    funext x
    unfold Form.pullback
    rw [mfderiv_id]
    rfl
  rw [hid] at h
  exact h

end CannasHarness.Smooth.Ch15ChartNaturality
#print axioms CannasHarness.Smooth.Ch15ChartNaturality.realForm_inChart_transition

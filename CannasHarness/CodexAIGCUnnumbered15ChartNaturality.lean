import CannasHarness.CodexAIGCUnnumbered15GlobalPointwise

/-! Naturality of the actual within-chart exterior derivative under
actual chart changes, and its identification with the global definition. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Set Filter

namespace CannasHarness.Smooth.Ch15ChartNaturality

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

/-- The actual coordinate descriptions of the given form agree by
pullback on the transition source, before taking a derivative. -/
theorem inChart_eqOn_transitionPullback (β : ComplexForm E M k) (p q : M) :
    let t := chartTransition (E := E) p q
    EqOn (ComplexForm.inChart β p)
      (fun y => (ComplexForm.inChart β q (t y)).compContinuousLinearMap
        (fderivWithin ℝ t t.source y)) t.source := by
  dsimp only
  let t := chartTransition (E := E) p q
  intro y hy
  have hys : (chartAt E p).symm y ∈ (chartAt E q).source :=
    ((chartTransition_source (E := E) p q) ▸ hy).2
  have hpoint : (chartAt E q).symm (t y) = (chartAt E p).symm y :=
    (chartAt E q).left_inv hys
  have ht : fderivWithin ℝ t t.source y = fderiv ℝ t y :=
    fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)
  change ComplexForm.inChart β p y = (ComplexForm.inChart β q (t y)).compContinuousLinearMap
    (fderivWithin ℝ t t.source y)
  rw [ht, chartTransition_fderiv p q y hy]
  let W (x : M) : E [⋀^Fin k]→L[ℝ] ℂ := β x
  let x := (chartAt E p).symm y
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  let Dq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q).symm (t y)
  let Aq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q) x
  change (W x).compContinuousLinearMap Dp =
    ((W ((chartAt E q).symm (t y))).compContinuousLinearMap Dq).compContinuousLinearMap
      (Aq.comp Dp)
  rw [congrArg W hpoint]
  have hq : Dq.comp Aq = ContinuousLinearMap.id ℝ E := chartInverse_forwardDeriv q _ hys
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  congr 1
  funext i
  exact (DFunLike.congr_fun hq (Dp (v i))).symm

/-- For a smooth form, taking its literal coordinate exterior derivative
commutes with the actual transition pullback on the open overlap. -/
theorem chartExteriorDerivative_transition (β : ComplexForm E M k) (hβ : ComplexForm.IsSmooth β)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    let t := chartTransition (E := E) p q
    extDerivWithin (ComplexForm.inChart β p) (chartAt E p).target y =
      (extDerivWithin (ComplexForm.inChart β q) (chartAt E q).target (t y)).compContinuousLinearMap
        (fderiv ℝ t y) := by
  dsimp only
  let t := chartTransition (E := E) p q
  have hyp : y ∈ (chartAt E p).target :=
    ((chartTransition_source (E := E) p q) ▸ hy).1
  have hp : extDerivWithin (ComplexForm.inChart β p) (chartAt E p).target y =
      extDerivWithin (ComplexForm.inChart β p) t.source y := by
    simp only [extDerivWithin, fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hyp),
      fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]
  have hv : MapsTo t t.source (chartAt E q).target := chartTransition_mapsTo p q
  rw [hp, extDerivWithin_congr' (inChart_eqOn_transitionPullback β p q) hy]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  rw [extDerivWithin_pullback ((hβ q).differentiableOn (by simp) _ (hv hy))
    (chartTransition_contDiffAt p q y hy).contDiffWithinAt h2
    t.open_source.uniqueDiffOn (subset_closure (t.open_source.interior_eq.symm ▸ hy)) hy hv,
    fderivWithin_of_mem_nhds (t.open_source.mem_nhds hy)]

/-- The selected-centre definition of the global exterior derivative,
when written in any fixed chart, is exactly the ordinary derivative
of the original chart presentation. -/
theorem inChart_exteriorDerivative_eqOn (β : ComplexForm E M k) (hβ : ComplexForm.IsSmooth β)
    (p : M) : EqOn (ComplexForm.inChart (ComplexForm.exteriorDerivative β) p)
      (extDerivWithin (ComplexForm.inChart β p) (chartAt E p).target) (chartAt E p).target := by
  intro y hy
  let q := (chartAt E p).symm y
  let t := chartTransition (E := E) p q
  have hyt : y ∈ t.source := by
    rw [chartTransition_source]
    exact ⟨hy, mem_chart_source E q⟩
  have h := chartExteriorDerivative_transition β hβ p q y hyt
  dsimp only at h
  rw [chartTransition_fderiv p q y hyt] at h
  rw [h]
  rfl

/-- The actual exterior derivative of a smooth form is smooth in every
fixed chart. No zero extension outside a chart target is needed. -/
theorem exteriorDerivative_isSmooth (β : ComplexForm E M k) (hβ : ComplexForm.IsSmooth β) :
    ComplexForm.IsSmooth (ComplexForm.exteriorDerivative β) := by
  intro p
  let s := (chartAt E p).target
  have h1 : (∞ : WithTop ENat) + 1 ≤ ∞ := by rw [ENat.coe_top_add_one]
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (ComplexForm.inChart β p) s) s :=
    (hβ p).fderivWithin (chartAt E p).open_target.uniqueDiffOn h1
  let L : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin (k+1)]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
  have hExt : ContDiffOn ℝ ∞ (extDerivWithin (ComplexForm.inChart β p) s) s := by
    change ContDiffOn ℝ ∞ (L ∘ fderivWithin ℝ (ComplexForm.inChart β p) s) s
    exact L.contDiff.comp_contDiffOn hd
  exact hExt.congr (inChart_exteriorDerivative_eqOn β hβ p)

#print axioms chartTransition_fderiv
#print axioms inChart_eqOn_transitionPullback
#print axioms chartExteriorDerivative_transition
#print axioms inChart_exteriorDerivative_eqOn
#print axioms exteriorDerivative_isSmooth

end CannasHarness.Smooth.Ch15ChartNaturality

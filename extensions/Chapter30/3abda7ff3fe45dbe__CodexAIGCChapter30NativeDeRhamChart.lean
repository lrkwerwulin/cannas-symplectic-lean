import CannasHarness.CodexAIGCChapter30NativeDeRhamTensorCalc

/-! Local actual pullback calculus on manifolds, and agreement of the
chosen-centre exterior derivative with its expression in every chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

/-- Local expression of a smooth map, with independent chart centres. -/
def nativeChartMap (f : M → B) (p : M) (q : B) : E → F :=
  (chartAt F q) ∘ f ∘ (chartAt E p).symm

private theorem chartForwardDiff (p : M) {x : M} (hx : x ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx

private theorem chartBackwardDiff (p : M) {x : E} (hx : x ∈ (chartAt E p).target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm x :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx

theorem nativeChartMap_smoothAt {f : M → B} {p : M} {q : B} {y : E}
    (hy : y ∈ (chartAt E p).target) (hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ((chartAt E p).symm y)) :
    ContDiffAt ℝ ∞ (nativeChartMap (E := E) (F := F) f p q) y :=
  ((chartForwardDiff (E := F) q hB).comp y (hf.comp y (chartBackwardDiff p hy))).contDiffAt

theorem nativeChartMap_fderiv {f : M → B} {p : M} {q : B} {y : E}
    (hy : y ∈ (chartAt E p).target) (hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ((chartAt E p).symm y)) :
    fderiv ℝ (nativeChartMap (E := E) (F := F) f p q) y =
      (show F →L[ℝ] F from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q) (f ((chartAt E p).symm y))).comp
        ((show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f ((chartAt E p).symm y)).comp
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y)) := by
  let d := (chartAt E p).symm
  have hd := (chartBackwardDiff p hy).mdifferentiableAt (by simp)
  have hfd := hf.mdifferentiableAt (by simp)
  have hqd := (chartForwardDiff (E := F) q hB).mdifferentiableAt (by simp)
  change fderiv ℝ ((chartAt F q) ∘ (f ∘ d)) y = _
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hqd (hfd.comp y hd), mfderiv_comp y hfd hd]
  rfl

theorem chart_inv_comp_deriv (p : M) {x : M} (hx : x ∈ (chartAt E p).source) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p x)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) x) = ContinuousLinearMap.id ℝ E := by
  let e := chartAt E p
  let he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    ⟨fun _ hx => ((chartForwardDiff p hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun _ hy => ((chartBackwardDiff p hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  exact he.symm_comp_deriv hx

/-- Exact coordinate expression before differentiating; no smoothness
assumption on the coefficients of the tensor is needed here. -/
theorem nativeChart_pullback_point {k : ℕ} (α : Form F B k) {f : M → B}
    {p : M} {q : B} {y : E} (hy : y ∈ (chartAt E p).target)
    (hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ((chartAt E p).symm y)) :
    Form.inChart (Form.pullback (E := E) f α) p y =
      (Form.inChart α q (nativeChartMap (E := E) (F := F) f p q y)).compContinuousLinearMap
        (fderiv ℝ (nativeChartMap (E := E) (F := F) f p q) y) := by
  let x := (chartAt E p).symm y
  let z := f x
  let t := nativeChartMap (E := E) (F := F) f p q y
  let Dx : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  let Df : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  let Dq : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q) z
  let Invq : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q).symm t
  let A (b : B) : NativeAlt F k := α b
  have he : (chartAt F q).symm t = z := (chartAt F q).left_inv hB
  have hi : Invq.comp Dq = ContinuousLinearMap.id ℝ F := chart_inv_comp_deriv (E := F) q hB
  rw [nativeChartMap_fderiv hy hB hf]
  change ((A z).compContinuousLinearMap Df).compContinuousLinearMap Dx =
    ((A ((chartAt F q).symm t)).compContinuousLinearMap Invq).compContinuousLinearMap
      (Dq.comp (Df.comp Dx))
  rw [he]
  ext v
  change A z (fun i => Df (Dx (v i))) = A z (fun i => Invq (Dq (Df (Dx (v i)))))
  congr 1
  exact funext (fun i => (DFunLike.congr_fun hi (Df (Dx (v i)))).symm)

theorem nativeChart_pullback_eventually {k : ℕ} (α : Form F B k) {f : M → B} {U : Set M}
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (hU : IsOpen U)
    {p : M} {q : B} {y : E} (hy : y ∈ (chartAt E p).target) (hM : (chartAt E p).symm y ∈ U)
    (hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source) :
    Form.inChart (Form.pullback (E := E) f α) p =ᶠ[𝓝 y]
      (fun w => (Form.inChart α q (nativeChartMap (E := E) (F := F) f p q w)).compContinuousLinearMap
        (fderiv ℝ (nativeChartMap (E := E) (F := F) f p q) w)) := by
  have hc := (chartBackwardDiff p hy).continuousAt
  have hfc := ((hf _ hM).contMDiffAt (hU.mem_nhds hM)).continuousAt.comp hc
  filter_upwards [(chartAt E p).open_target.mem_nhds hy, hc.eventually_mem (hU.mem_nhds hM),
    hfc.eventually_mem ((chartAt F q).open_source.mem_nhds hB)] with w hw hwU hwB
  exact nativeChart_pullback_point α hw hwB ((hf _ hwU).contMDiffAt (hU.mem_nhds hwU))

/-- Actual smoothness of pullback, locally on every open domain where the
map is smooth. -/
theorem nativePullback_isSmoothOnChart {k : ℕ} (α : Form F B k) (hα : α.IsSmooth)
    {f : M → B} {U : Set M} (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (hU : IsOpen U)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) (hM : (chartAt E p).symm y ∈ U) :
    ContDiffAt ℝ ∞ (Form.inChart (Form.pullback (E := E) f α) p) y := by
  let q := f ((chartAt E p).symm y)
  let t := nativeChartMap (E := E) (F := F) f p q
  have hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source := mem_chart_source F q
  have ht : ContDiffAt ℝ ∞ t y :=
    nativeChartMap_smoothAt hy hB ((hf _ hM).contMDiffAt (hU.mem_nhds hM))
  have hq : t y ∈ (chartAt F q).target := (chartAt F q).map_source hB
  have hω := ((hα q) _ hq).contDiffAt ((chartAt F q).open_target.mem_nhds hq)
  have hd := ht.fderiv_right (m := ∞) (by simp)
  exact (tensorPullback_smoothAt (hω.comp y ht) hd).congr_of_eventuallyEq
    (nativeChart_pullback_eventually α hf hU hy hM hB)

theorem nativePullback_isSmooth {k : ℕ} (α : Form F B k) (hα : α.IsSmooth)
    {f : M → B} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    (Form.pullback (E := E) f α).IsSmooth := by
  intro p y hy
  exact (nativePullback_isSmoothOnChart α hα hf.contMDiffOn isOpen_univ p y hy
    (mem_univ _)).contDiffWithinAt

private theorem minSmoothness_two_real : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

theorem nativeChart_pullback_extDeriv {k : ℕ} (α : Form F B k) (hα : α.IsSmooth)
    {f : M → B} {U : Set M} (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (hU : IsOpen U)
    {p : M} {q : B} {y : E} (hy : y ∈ (chartAt E p).target) (hM : (chartAt E p).symm y ∈ U)
    (hB : f ((chartAt E p).symm y) ∈ (chartAt F q).source) :
    extDerivWithin (Form.inChart (Form.pullback (E := E) f α) p) (chartAt E p).target y =
      ContinuousAlternatingMap.compContinuousLinearMap
        (extDerivWithin (Form.inChart α q) (chartAt F q).target (nativeChartMap (E := E) (F := F) f p q y))
        (fderiv ℝ (nativeChartMap (E := E) (F := F) f p q) y) := by
  let t := nativeChartMap (E := E) (F := F) f p q
  have ht : ContDiffAt ℝ ∞ t y :=
    nativeChartMap_smoothAt hy hB ((hf _ hM).contMDiffAt (hU.mem_nhds hM))
  have hq : t y ∈ (chartAt F q).target := (chartAt F q).map_source hB
  have hω := ((hα q) _ hq).contDiffAt ((chartAt F q).open_target.mem_nhds hq)
  have he := nativeChart_pullback_eventually α hf hU hy hM hB
  have hqt : nativeChartMap (E := E) (F := F) f p q y ∈ (chartAt F q).target := hq
  simp only [extDerivWithin, fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy)]
  rw [fderivWithin_of_mem_nhds ((chartAt F q).open_target.mem_nhds hqt), he.fderiv_eq]
  exact extDeriv_pullback (hω.differentiableAt (by simp)) ht minSmoothness_two_real

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem id_pullback {k : ℕ} (α : Form E M k) :
    Form.pullback (E := E) (id : M → M) α = α := by
  funext p
  change (show NativeAlt E k from α p).compContinuousLinearMap
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p) = α p
  rw [mfderiv_id]
  rfl

/-- On the whole valid part of each chart the chosen-centre definition
agrees with the ordinary coordinate exterior derivative. -/
theorem nativeExteriorDerivative_inChart {k : ℕ} (α : Form E M k) (hα : α.IsSmooth)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    Form.inChart α.exteriorDerivative p y =
      extDerivWithin (Form.inChart α p) (chartAt E p).target y := by
  let q := (chartAt E p).symm y
  have hq : (id : M → M) ((chartAt E p).symm y) ∈ (chartAt E q).source :=
    mem_chart_source E q
  have hT := nativeChart_pullback_extDeriv α hα
    ((contMDiff_id (I := 𝓘(ℝ,E))).contMDiffOn (s := (univ : Set M))) isOpen_univ
    hy (mem_univ _) hq
  rw [id_pullback] at hT
  have hf := nativeChartMap_fderiv (f := id) hy hq (contMDiffAt_id (I := 𝓘(ℝ,E)))
  let Dq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E q) q
  let Ip : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  change fderiv ℝ (nativeChartMap (E := E) (F := E) id p q) y =
    Dq.comp ((show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : M → M) q).comp Ip) at hf
  rw [mfderiv_id] at hf
  have he : (show E →L[ℝ] E from ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E) q)).comp Ip = Ip := rfl
  rw [he] at hf
  rw [hf] at hT
  rw [hT]
  rfl

end CannasHarness.Smooth.Ch30CartanPrincipal

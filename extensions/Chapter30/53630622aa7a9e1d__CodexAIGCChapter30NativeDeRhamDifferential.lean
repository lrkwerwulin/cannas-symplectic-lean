import CannasHarness.CodexAIGCChapter30NativeDeRhamChart

/-! The native real exterior derivative is smooth, linear on smooth
forms, squares to zero, and commutes with actual smooth pullbacks. -/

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

theorem nativeExteriorDerivative_isSmooth {k : ℕ} (α : Form E M k) (hα : α.IsSmooth) :
    α.exteriorDerivative.IsSmooth := by
  intro p
  let s := (chartAt E p).target
  have h1 : (∞ : WithTop ENat) + 1 ≤ ∞ := by simp
  have hd := (hα p).fderivWithin (chartAt E p).open_target.uniqueDiffOn (m := ∞) h1
  let L : (E →L[ℝ] NativeAlt E k) →L[ℝ] NativeAlt E (k+1) :=
    alternatizeUncurryFinCLM ℝ E ℝ
  have ht : ContDiffOn ℝ ∞ (extDerivWithin (Form.inChart α p) s) s := by
    change ContDiffOn ℝ ∞ (L ∘ fderivWithin ℝ (Form.inChart α p) s) s
    exact L.contDiff.comp_contDiffOn hd
  exact ht.congr (fun _ hy => nativeExteriorDerivative_inChart α hα p hy)

theorem nativeExteriorDerivative_pullback {k : ℕ} (α : Form F B k) (hα : α.IsSmooth)
    {f : M → B} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    (Form.pullback (E := E) f α).exteriorDerivative = Form.pullback f α.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let q := f p
  let c := chartAt F q
  let y := e p
  have hp := mem_chart_source E p
  have hy : y ∈ e.target := e.map_source hp
  have hp' : e.symm y = p := e.left_inv hp
  have hB : f (e.symm y) ∈ c.source := by rw [hp']; exact mem_chart_source F q
  have H := nativeChart_pullback_extDeriv α hα
    (hf.contMDiffOn (s := (univ : Set M))) isOpen_univ hy (mem_univ _) hB
  have ht := nativeChartMap_fderiv hy hB ((hf (e.symm y)))
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let Ip : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let Dq : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c q
  let Df : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p
  have hval : nativeChartMap f p q y = c q := by
    change c (f (e.symm y)) = c q
    rw [hp']
  have hDf : fderiv ℝ (nativeChartMap f p q) y = Dq.comp (Df.comp Ip) := by
    change fderiv ℝ (nativeChartMap f p q) y =
      (show F →L[ℝ] F from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c (f (e.symm y))).comp
      ((show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f (e.symm y)).comp Ip) at ht
    rw [ht, hp']
  have hi : Ip.comp Dp = ContinuousLinearMap.id ℝ E := chart_inv_comp_deriv p hp
  let dα : NativeAlt F (k+1) := extDerivWithin (Form.inChart α q) c.target (c q)
  change ((extDerivWithin (Form.inChart (Form.pullback (E := E) f α) p) e.target y)
    : NativeAlt E (k+1)).compContinuousLinearMap Dp =
    (dα.compContinuousLinearMap Dq).compContinuousLinearMap Df
  rw [H, hval, hDf]
  apply ContinuousAlternatingMap.ext
  intro v
  change dα (fun i => Dq (Df (Ip (Dp (v i))))) = dα (fun i => Dq (Df (v i)))
  congr 1
  exact funext (fun i => congrArg (fun w => Dq (Df w)) (DFunLike.congr_fun hi (v i)))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeInChart_add {k : ℕ} (α β : Form E M k) (p : M) :
    Form.inChart (α+β) p = Form.inChart α p + Form.inChart β p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeInChart_smul {k : ℕ} (c : ℝ) (α : Form E M k) (p : M) :
    Form.inChart (c • α) p = c • Form.inChart α p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeInChart_zero {k : ℕ} (p : M) :
    Form.inChart (0 : Form E M k) p = 0 := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeExteriorDerivative_add {k : ℕ} (α β : Form E M k) (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    (α + β).exteriorDerivative = α.exteriorDerivative + β.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hp := e.map_source (mem_chart_source E p)
  change (extDerivWithin (Form.inChart (α+β) p) e.target (e p)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [nativeInChart_add, extDerivWithin_add (e.open_target.uniqueDiffWithinAt hp)
    ((hα p (e p) hp).differentiableWithinAt (by simp)) ((hβ p (e p) hp).differentiableWithinAt (by simp))]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeExteriorDerivative_smul {k : ℕ} (c : ℝ) (α : Form E M k) :
    (c • α).exteriorDerivative = c • α.exteriorDerivative := by
  funext p
  let e := chartAt E p
  change (extDerivWithin (Form.inChart (c • α) p) e.target (e p)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [nativeInChart_smul, extDerivWithin_smul _ _ (e.open_target.uniqueDiffWithinAt
    (e.map_source (mem_chart_source E p)))]
  rfl

theorem nativeExteriorDerivative_squared {k : ℕ} (α : Form E M k) (hα : α.IsSmooth) :
    α.exteriorDerivative.exteriorDerivative = 0 := by
  funext p
  let e := chartAt E p
  have hp : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have he := extDerivWithin_congr' (fun _ hy => nativeExteriorDerivative_inChart α hα p hy) hp
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hzero := extDerivWithin_extDerivWithin_apply (hα p _ hp) h2
    e.open_target.uniqueDiffOn (subset_closure (e.open_target.interior_eq.symm ▸ hp))
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart α.exteriorDerivative p) e.target (e p))
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = 0
  rw [he, hzero hp]
  rfl

end CannasHarness.Smooth.Ch30CartanPrincipal

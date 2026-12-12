import CannasHarness.Chapter29PredicateLevelNativeInclusion
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Mapping INTO the exact frozen predicate-level atlas. Ambient
smoothness is proved sufficient via its actual global chart formulas;
no new charted space or embedding witness is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29FixedPredicateLevelCharts
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
open CannasHarness.Chapter29PredicateLevelNativeInclusion
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} (hp : ∀x,p x↔f x=0)
  (L : {x : E // p x}→(E→L[ℝ]F))
  (C : ∀z : {x : E // p x},SmoothAmbientSubmersionChart f (L z) z.val)
  (A : ∀z : {x : E // p x},(L z).ker≃L[ℝ]H)
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  (IX : ModelWithCorners ℝ EX HX) (g : X→{x : E // p x})

/-- Into the SAME constructed level atlas, native C-infinity is
exactly native C-infinity of the actual ambient composition. -/
theorem predicateLevelMap_contMDiff_iff :
    letI := predicateLevelChartedSpace hp L C A
    ContMDiff IX 𝓘(ℝ,H) ∞ g ↔
      ContMDiff IX 𝓘(ℝ,E) ∞ (fun x↦(g x).val) := by
  letI := predicateLevelChartedSpace hp L C A
  constructor
  · intro hg
    exact (predicateLevelInclusion_contMDiff hp L C A).comp hg
  · intro hg x
    rw [contMDiffAt_iff_target]
    refine ⟨(hg.continuous.subtype_mk (fun x↦(g x).property)).continuousAt,?_⟩
    have hFormula : ContDiff ℝ ∞ (fun y : E↦A (g x) ((C (g x)).coordinates y).2) :=
      (A (g x)).contDiff.comp (C (g x)).forward_smooth.snd
    have hs := hFormula.contMDiff.comp hg
    change ContMDiffAt IX 𝓘(ℝ,H) ∞ (fun y↦A (g x) ((C (g x)).coordinates (g y).val).2) x
    exact hs x

/-- Useful actual smoothness constructor; its hypotheses describe the
original ambient map, not a supplied level smoothness witness. -/
theorem predicateLevelMap_contMDiff
    (hg : ContMDiff IX 𝓘(ℝ,E) ∞ (fun x↦(g x).val)) :
    letI := predicateLevelChartedSpace hp L C A
    ContMDiff IX 𝓘(ℝ,H) ∞ g :=
  (predicateLevelMap_contMDiff_iff hp L C A IX g).mpr hg

/-- Actual scalar curve derivative in the SAME level atlas. The native
chain rule through the proved injective inclusion identifies it with
the actual ambient derivative transported through the exact tangent
kernel equivalence. This is not a formal tangent-space relabelling. -/
theorem predicateLevelCurve_hasMFDerivAt
    (c : ℝ→{x : E // p x}) (hc : ContDiff ℝ ∞ (fun t↦(c t).val))
    (t : ℝ) (d : E) (hd : HasDerivAt (fun t↦(c t).val) d t)
    (hL : L (c t) d=0) :
    letI := predicateLevelChartedSpace hp L C A
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,H) c t
      (ContinuousLinearMap.toSpanSingleton ℝ
        ((predicateLevelTangentKernelEquiv hp L C A (c t)).symm ⟨d,hL⟩)) := by
  letI := predicateLevelChartedSpace hp L C A
  have hs := predicateLevelMap_contMDiff hp L C A 𝓘(ℝ,ℝ) c hc.contMDiff
  have hm := (hs t).mdifferentiableAt (by simp)
  have hj := predicateLevelInclusion_hasMFDerivAt hp L C A (c t)
  have he := hasMFDerivAt_unique (hj.comp t hm.hasMFDerivAt) hd.hasFDerivAt.hasMFDerivAt
  apply hm.hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  apply (predicateLevelTangentKernelEquiv hp L C A (c t)).injective
  apply Subtype.ext
  have h := congrArg (fun u : ℝ→L[ℝ]E↦u r) he
  change ((A (c t)).symm (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,H) c t r) : E)=_
  change ((A (c t)).symm (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,H) c t r) : E)=r•d at h
  change ((A (c t)).symm (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,H) c t r) : E)=
    ((A (c t)).symm (ContinuousLinearMap.toSpanSingleton ℝ ((A (c t)) ⟨d,hL⟩) r) : E)
  rw [ContinuousLinearMap.toSpanSingleton_apply,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  exact h

end CannasHarness.Chapter29PredicateLevelNativeMaps

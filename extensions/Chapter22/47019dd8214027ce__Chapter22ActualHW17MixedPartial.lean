import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! At a genuine C² local multiplication chart, the two ordered mixed
partials obtained by differentiating the two partial maps coincide. This
version uses only a C² germ, not a globally differentiable extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Topology
open Filter
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualMixedPartial_germ {M : E × F → W} {a : E} {b : F}
    (hM : ContDiffAt ℝ 2 M (a,b)) (u : E) (v : F) :
    fderiv ℝ (fun p : E => fderiv ℝ (fun q : F => M (p,q)) b v) a u =
      fderiv ℝ (fun q : F => fderiv ℝ (fun p : E => M (p,q)) a u) b v := by
  let il : E →L[ℝ] E × F := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)
  let ir : F →L[ℝ] E × F := (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
  let dl : (E × F →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W (u,0)
  let dr : (E × F →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W (0,v)
  have hl (p : E) : HasFDerivAt (fun q : E => (q,b)) il p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const b p)
  have hr (q : F) : HasFDerivAt (fun p : F => (a,p)) ir q :=
    (hasFDerivAt_const a q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
  have hglob : ∀ᶠ p in 𝓝 (a,b), ContDiffAt ℝ 2 M p := hM.eventually (by norm_num)
  have exl :
      (fun p : E => fderiv ℝ (fun q : F => M (p,q)) b v) =ᶠ[𝓝 a]
      (fun p => dr (fderiv ℝ M (p,b))) := by
    filter_upwards [(hl a).continuousAt.tendsto.eventually hglob] with p hp
    have hsc : HasFDerivAt (fun q : F => (p,q)) ir b :=
      (hasFDerivAt_const p b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b)
    have hx := ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp b hsc).fderiv
    change fderiv ℝ (fun q : F => M (p,q)) b = _ at hx
    rw [hx]
    rfl
  have exr :
      (fun q : F => fderiv ℝ (fun p : E => M (p,q)) a u) =ᶠ[𝓝 b]
      (fun q => dl (fderiv ℝ M (a,q))) := by
    filter_upwards [(hr b).continuousAt.tendsto.eventually hglob] with q hq
    have hsc : HasFDerivAt (fun p : E => (p,q)) il a :=
      (hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const q a)
    have hx := ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp a hsc).fderiv
    change fderiv ℝ (fun p : E => M (p,q)) a = _ at hx
    rw [hx]
    rfl
  have hD : HasFDerivAt (fderiv ℝ M) (fderiv ℝ (fderiv ℝ M) (a,b)) (a,b) :=
    ((hM.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdl := (dr.hasFDerivAt.comp a (hD.comp a (hl a))).fderiv
  have hdr := (dl.hasFDerivAt.comp b (hD.comp b (hr b))).fderiv
  change fderiv ℝ (fun p : E => dr (fderiv ℝ M (p,b))) a = _ at hdl
  change fderiv ℝ (fun q : F => dl (fderiv ℝ M (a,q))) b = _ at hdr
  rw [exl.fderiv_eq,exr.fderiv_eq,hdl,hdr]
  have hs : IsSymmSndFDerivAt ℝ M (a,b) :=
    hM.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  exact hs.eq (u,0) (0,v)

#print axioms actualMixedPartial_germ
end CannasHarness.Smooth.Ch22HW17.NativeGroup

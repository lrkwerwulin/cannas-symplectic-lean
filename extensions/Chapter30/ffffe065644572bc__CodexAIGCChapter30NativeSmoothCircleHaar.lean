import CannasHarness.CodexAIGCChapter30NativeFixedPointHaarAverage
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Differentiation of genuine normalized compact circle Haar averages
in finite-dimensional real charts, with all derivative bounds derived
from compactness rather than imposed on the application. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Function Metric

namespace CannasHarness.Smooth.NativeCartanExcision

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact Haar integration of a jointly continuous function on a real open chart. -/
theorem circleHaar_integral_continuousOn {s : Set D} (hs : IsOpen s) {f : Circle → D → F}
    (h : ContinuousOn (uncurry f) (univ ×ˢ s)) :
    ContinuousOn (fun x => ∫ g, f g x ∂fixedPointCircleHaar) s := by
  haveI : LocallyCompactSpace s := hs.locallyCompactSpace
  let k := fun (x : s) (g : Circle) => f g x.val
  have hk : Continuous k.uncurry := by
    apply h.comp_continuous (f := fun z : s × Circle => (z.2,z.1.val))
    · exact continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    · exact fun z => ⟨mem_univ _,z.1.property⟩
  have H := continuous_parametric_integral_of_continuous
    (μ := fixedPointCircleHaar) (f := k) hk isCompact_univ
  apply continuousOn_iff_continuous_restrict.2
  change Continuous (fun x : s => ∫ g, f g x.val ∂fixedPointCircleHaar)
  simpa only [Measure.restrict_univ,k] using H

/-- True parameter derivative of the Haar average. Compact smaller
closed balls provide uniform operator-norm domination. -/
theorem circleHaar_integral_hasFDerivAt {s : Set D} (hs : IsOpen s) {f : Circle → D → F}
    {df : Circle → D → D →L[ℝ] F}
    (hf : ContinuousOn (uncurry f) (univ ×ˢ s))
    (hdf : ContinuousOn (uncurry df) (univ ×ˢ s))
    (hd : ∀ g x, x ∈ s → HasFDerivAt (f g) (df g x) x)
    {x : D} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ g, f g y ∂fixedPointCircleHaar)
      (∫ g, df g x ∂fixedPointCircleHaar) x := by
  have hfc (y : D) (hy : y ∈ s) : Continuous (fun g => f g y) :=
    hf.comp_continuous (f := fun g : Circle => (g,y))
      (continuous_id.prodMk continuous_const) (fun g => ⟨mem_univ g,hy⟩)
  have hdfc (y : D) (hy : y ∈ s) : Continuous (fun g => df g y) :=
    hdf.comp_continuous (f := fun g : Circle => (g,y))
      (continuous_id.prodMk continuous_const) (fun g => ⟨mem_univ g,hy⟩)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  have hsmall : closedBall x (r/2) ⊆ s :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hc : IsCompact ((univ : Set Circle) ×ˢ closedBall x (r/2)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hm : ContinuousOn (fun z : Circle × D => ‖df z.1 z.2‖)
      (univ ×ˢ closedBall x (r/2)) :=
    hdf.norm.mono (prod_mono_right hsmall)
  obtain ⟨c,hc⟩ := hc.bddAbove_image hm
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := fixedPointCircleHaar)
    (F := fun y g => f g y) (F' := fun y g => df g y)
    (s := closedBall x (r/2)) (bound := fun _ : Circle => c)
    (closedBall_mem_nhds _ (by positivity))
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => (hfc y hy).aestronglyMeasurable
  · exact (hfc x hx).integrable_of_hasCompactSupport isClosed_closure.isCompact
  · exact (hdfc x hx).aestronglyMeasurable
  · exact Eventually.of_forall fun g y hy => hc (mem_image_of_mem _ (show (g,y) ∈ (univ : Set Circle) ×ˢ closedBall x (r/2) from ⟨mem_univ g,hy⟩))
  · exact integrable_const c
  · exact Eventually.of_forall fun g y hy => hd g y (hsmall hy)

omit [FiniteDimensional ℝ D] in
/-- Partial parameter derivative remains jointly smooth in the circle
and the base coordinate. Both differentiated fibers are actual
normed vector spaces, so their tangent coordinate changes are identity. -/
theorem circleHaar_partialFDeriv_contMDiffOn {s : Set D} (hs : IsOpen s)
    {n : WithTop ℕ∞} {f : Circle → D → F}
    (h : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,F) (n+1) (uncurry f) (univ ×ˢ s)) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] F) n
      (fun z : Circle × D => fderiv ℝ (f z.1) z.2) (univ ×ˢ s) := by
  let I := 𝓡 1
  let J := 𝓘(ℝ,D)
  let K := 𝓘(ℝ,F)
  let t : Set (Circle × D) := univ ×ˢ s
  let q : (Circle × D) → D → F := fun z y => f z.1 y
  intro z hz
  have hq : ContMDiffWithinAt ((I.prod J).prod J) K (n+1) (uncurry q) (t ×ˢ s) (z,z.2) := by
    apply (h z hz).comp (z,z.2)
      (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
    exact fun x hx => ⟨mem_univ _,hx.2⟩
  have H := hq.mfderivWithin (m := n) (g := fun z : Circle × D => z.2)
    contMDiffWithinAt_snd hz (fun x hx => hx.2) le_rfl
    (hs.uniqueDiffOn.uniqueMDiffOn : UniqueMDiffOn J s)
  rw [inTangentCoordinates_model_space] at H
  apply H.congr
  · intro y hy
    rw [mfderivWithin_eq_fderivWithin,fderivWithin_of_isOpen hs hy.2]
  · rw [mfderivWithin_eq_fderivWithin,fderivWithin_of_isOpen hs hz.2]

/-- Integrating a jointly smooth function over the actual compact
circle preserves all orders of real chart smoothness. -/
theorem circleHaar_integral_contDiffOn [CompleteSpace F]
    {s : Set D} (hs : IsOpen s) {f : Circle → D → F}
    (h : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,F) ∞ (uncurry f) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun x => ∫ g, f g x ∂fixedPointCircleHaar) s := by
  rw [contDiffOn_infty]
  suffices hall : ∀ n : ℕ, ∀ k : Circle → D → F,
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,F) n (uncurry k) (univ ×ˢ s) →
      ContDiffOn ℝ n (fun x => ∫ g, k g x ∂fixedPointCircleHaar) s from
    fun n => hall n f (contMDiffOn_infty.mp h n)
  intro n
  induction n with
  | zero =>
    intro k hk
    exact contDiffOn_zero.mpr (circleHaar_integral_continuousOn hs hk.continuousOn)
  | succ n ih =>
    intro k hk
    let d : Circle → D → D →L[ℝ] F := fun g x => fderiv ℝ (k g) x
    have hds : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] F) n
        (uncurry d) (univ ×ˢ s) :=
      circleHaar_partialFDeriv_contMDiffOn hs (n := n) (by simpa using hk)
    have hkd (g : Circle) (x : D) (hx : x ∈ s) : HasFDerivAt (k g) (d g x) x := by
      have hslice : ContMDiffWithinAt 𝓘(ℝ,D) 𝓘(ℝ,F) (n+1) (k g) s x :=
        (hk (g,x) ⟨mem_univ g,hx⟩).comp x
          (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) (fun y hy => ⟨mem_univ g,hy⟩)
      have hc : ContDiffAt ℝ (n+1) (k g) x :=
        contMDiffAt_iff_contDiffAt.mp (hslice.contMDiffAt (hs.mem_nhds hx))
      exact (hc.differentiableAt (by positivity)).hasFDerivAt
    have hA (x : D) (hx : x ∈ s) :
        HasFDerivAt (fun y => ∫ g, k g y ∂fixedPointCircleHaar)
          (∫ g, d g x ∂fixedPointCircleHaar) x :=
      circleHaar_integral_hasFDerivAt hs hk.continuousOn hds.continuousOn hkd hx
    have hsuc : ContDiffOn ℝ ((n : WithTop ℕ∞)+1) (fun y => ∫ g, k g y ∂fixedPointCircleHaar) s := by
      apply (contDiffOn_succ_iff_fderiv_apply hs.uniqueDiffOn).mpr
      refine ⟨fun x hx => (hA x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · intro v
        let l : Circle → D → F := fun g x => d g x v
        have hl : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,D)) 𝓘(ℝ,F) n (uncurry l) (univ ×ˢ s) :=
          hds.clm_apply contMDiffOn_const
        apply (ih l hl).congr
        intro x hx
        have hcont : Continuous (fun g => d g x) :=
          hds.continuousOn.comp_continuous (f := fun g : Circle => (g,x))
            (continuous_id.prodMk continuous_const) (fun g => ⟨mem_univ g,hx⟩)
        rw [fderivWithin_of_isOpen hs hx,(hA x hx).fderiv]
        exact ContinuousLinearMap.integral_apply
          (hcont.integrable_of_hasCompactSupport isClosed_closure.isCompact) v
    simpa using hsuc

end CannasHarness.Smooth.NativeCartanExcision

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Smooth parameter integration on the actual closed real unit interval.
No extension of a jointly smooth-in-the-domain integrand outside the
closed interval, no smooth clip, and no formal interchange of infinite
derivatives is assumed. This is the analytic regularity of the relative
Poincaré integral for smooth collars (Cannas Lemma 30.6). -/
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval Topology
namespace NativeDHSmoothParameterIntegral

universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev I := Icc (0 : ℝ) 1

private def clip (t : ℝ) : ℝ := max 0 (min 1 t)
private theorem clip_mem (t : ℝ) : clip t ∈ I :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
private theorem clip_eq {t : ℝ} (ht : t ∈ I) : clip t = t := by
  unfold clip
  rw [min_eq_right ht.2,max_eq_right ht.1]
private theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clip_integral (f : ℝ → V) :
    (∫ t in (0 : ℝ)..1, f (clip t)) = ∫ t in (0 : ℝ)..1, f t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change f (clip t) = f t
  rw [clip_eq ht]

omit [NormedSpace ℝ E] in
private theorem continuousOn_slice {W : Type*} [TopologicalSpace W] {U : Set E}
    (u₀ : E × ℝ → W) (hu : ContinuousOn u₀ (U ×ˢ (univ : Set ℝ)))
    (x : E) (hx : x ∈ U) : Continuous (fun t : ℝ ↦ u₀ (x,t)) := by
  let q : ℝ → E × ℝ := fun t ↦ (x,t)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  exact ContinuousOn.comp_continuous (g := u₀) (f := q) hu hq (fun t ↦ ⟨hx,mem_univ t⟩)

omit [NormedSpace ℝ E] in
private theorem continuousOn_clip {W : Type*} [TopologicalSpace W] {U : Set E}
    (F : E × ℝ → W) (hF : ContinuousOn F (U ×ˢ I)) :
    ContinuousOn (fun q : E × ℝ ↦ F (q.1,clip q.2)) (U ×ˢ (univ : Set ℝ)) :=
  hF.comp (continuous_fst.prodMk (continuous_clip.comp continuous_snd)).continuousOn
    (fun q hq ↦ ⟨hq.1,clip_mem q.2⟩)

omit [NormedSpace ℝ E] in
/-- Continuous dependence follows from the genuinely continuous clipped
extension in t, which is identical on the actual unit interval. -/
theorem continuous_parameter_integral {U : Set E} (F : E × ℝ → V)
    (hF : ContinuousOn F (U ×ˢ I)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, F (x,t)) U := by
  let g (x : U) (t : ℝ) := F (x.1,clip t)
  let q (x : U × ℝ) : E × ℝ := (x.1.1,x.2)
  have hq : Continuous q :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hg : Continuous (Function.uncurry g) :=
    ContinuousOn.comp_continuous
      (g := fun p : E × ℝ ↦ F (p.1,clip p.2)) (f := q) (continuousOn_clip F hF) hq
      (fun p ↦ ⟨p.1.property,mem_univ p.2⟩)
  have h : Continuous (fun x : U ↦ ∫ t in (0 : ℝ)..1, g x t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1
  exact continuousOn_iff_continuous_restrict.mpr
    (h.congr (fun x ↦ clip_integral (fun t ↦ F (x.1,t))))

private theorem derivative_integral_local {U : Set E} (hU : IsOpen U)
    (F : E → ℝ → V) (D : E → ℝ → E →L[ℝ] V)
    (hF : ∀ y ∈ U, Continuous (F y))
    (hD : ContinuousOn (fun q : E × ℝ ↦ D q.1 q.2) (U ×ˢ (univ : Set ℝ)))
    (hDeriv : ∀ y ∈ U, ∀ t, HasFDerivAt (fun z ↦ F z t) (D y t) y)
    (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, D x t) x := by
  have hDx : Continuous (D x) := continuousOn_slice (fun q ↦ D q.1 q.2) hD x hx
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨bound,hbound⟩ := (hI.image hDx.norm).bddAbove
  let V₀ := U ×ˢ (univ : Set ℝ)
  let O := V₀ ∩ {q : E × ℝ | ‖D q.1 q.2‖ < bound + 1}
  have hVO : IsOpen V₀ := hU.prod isOpen_univ
  have hO : IsOpen O := hD.norm.isOpen_inter_preimage hVO (isOpen_Iio (a := bound + 1))
  have hline : ({x} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have he : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨⟨hx,mem_univ t⟩,(hbound (mem_image_of_mem _ ht)).trans_lt (lt_add_one _)⟩
  obtain ⟨A,C,hA,_,hxA,hIC,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hI hO hline
  have hAU : A ⊆ U := by
    intro y hy
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have hh : (y,(0 : ℝ)) ∈ O := hsub (show (y,(0 : ℝ)) ∈ A ×ˢ C from ⟨hy,hIC h0⟩)
    exact hh.1.1
  have hAt : A ∈ 𝓝 x := hA.mem_nhds (hxA (mem_singleton x))
  have hae : ∀ᵐ t ∂(volume.restrict (Ι (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 := by
    apply (ae_restrict_mem measurableSet_uIoc).mono
    intro t ht
    rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    exact uIoc_subset_uIcc ht
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (F := F) (F' := D) (a := 0) (b := 1)
    (bound := fun _ ↦ bound + 1) (x₀ := x) (s := A) hAt ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hAt] with y hy
    exact (hF y (hAU hy)).aestronglyMeasurable
  · exact (hF x hx).intervalIntegrable 0 1
  · exact hDx.aestronglyMeasurable
  · filter_upwards [hae] with t ht y hy
    have hh : (y,t) ∈ O := hsub (show (y,t) ∈ A ×ˢ C from ⟨hy,hIC ht⟩)
    exact (show ‖D y t‖ < bound + 1 from hh.2).le
  · exact continuous_const.intervalIntegrable 0 1
  · apply Eventually.of_forall
    intro t y hy
    exact hDeriv y (hAU hy) t

/-- Differentiation in the free variable only; the parsed closed interval
includes its endpoints and uses the actual relative joint derivative. -/
def spatialDerivative (F : E × ℝ → V) (U : Set E) (q : E × ℝ) : E →L[ℝ] V :=
  (fderivWithin ℝ F (U ×ˢ I) q).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem slice_hasFDerivAt {U : Set E} (hU : IsOpen U) (F : E × ℝ → V)
    (hF : DifferentiableOn ℝ F (U ×ˢ I)) (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ I) :
    HasFDerivAt (fun y ↦ F (y,t)) (spatialDerivative F U (x,t)) x := by
  let q (y : E) : E × ℝ := (y,t)
  have hq : HasFDerivAt q (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hD := (hF (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
  have hMap : MapsTo q U (U ×ˢ I) := fun y hy ↦ ⟨hy,ht⟩
  exact (hD.comp x hq.hasFDerivWithinAt hMap).hasFDerivAt (hU.mem_nhds hx)

/-- A native derivative of the genuine unit integral, across any open
spatial domain with relative first derivative continuous in all variables. -/
theorem hasFDerivAt_parameter_integral {U : Set E} (hU : IsOpen U) (F : E × ℝ → V)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ I)) (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F (y,t))
      (∫ t in (0 : ℝ)..1, spatialDerivative F U (x,t)) x := by
  let F₀ (y : E) (t : ℝ) := F (y,clip t)
  let D (y : E) (t : ℝ) := spatialDerivative F U (y,clip t)
  have hCL : ContinuousOn (spatialDerivative F U) (U ×ˢ I) :=
    (hF.continuousOn_fderivWithin (hU.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one) le_rfl).clm_comp continuousOn_const
  have hJ := continuousOn_clip F hF.continuousOn
  have hF₀ (y : E) (hy : y ∈ U) : Continuous (F₀ y) :=
    continuousOn_slice (fun q ↦ F₀ q.1 q.2) hJ y hy
  have hDer (y : E) (hy : y ∈ U) (t : ℝ) :
      HasFDerivAt (fun z ↦ F₀ z t) (D y t) y :=
    slice_hasFDerivAt hU F (hF.differentiableOn one_ne_zero) y hy (clip t) (clip_mem t)
  have h := derivative_integral_local hU F₀ D hF₀
    (continuousOn_clip (spatialDerivative F U) hCL) hDer x hx
  have hFunc : (fun y ↦ ∫ t in (0 : ℝ)..1, F₀ y t) = fun y ↦ ∫ t in (0 : ℝ)..1, F (y,t) :=
    funext fun y ↦ clip_integral (fun t ↦ F (y,t))
  rw [hFunc,show (∫ t in (0 : ℝ)..1, D x t) =
    ∫ t in (0 : ℝ)..1, spatialDerivative F U (x,t) from
      clip_integral (fun t ↦ spatialDerivative F U (x,t))] at h
  exact h

end NativeDHSmoothParameterIntegral

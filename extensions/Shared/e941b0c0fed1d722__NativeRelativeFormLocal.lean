import NativeRelativeFormExactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Native open-strip version of the relative differential-form step of
Cannas da Silva, Lemma 30.6. Only values of the actual form on the
open homotopy-stable domain are relevant. This is not the ambient collar. -/
set_option autoImplicit false
set_option maxHeartbeats 125000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Interval
namespace NativeRelativeFormHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def clip (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clip_mem (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clip t = t := by
  unfold clip
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clip_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    (∫ t in (0 : ℝ)..1, f (clip t)) = ∫ t in (0 : ℝ)..1, f t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change f (clip t) = f t
  rw [clip_eq ht]

/-- Stability under the real linear homotopy, including both endpoints. -/
def HomotopyStable (R : End E) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, pathMap R t x ∈ U

private theorem continuous_clip_path (R : End E) :
    Continuous (fun q : E × ℝ ↦ pathMap R (clip q.2)) := by
  unfold pathMap
  exact continuous_const.add ((continuous_clip.comp continuous_snd).smul continuous_const)

private theorem continuousOn_clip_integrand {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hU : HomotopyStable R U) (hB : ContinuousOn B U) :
    ContinuousOn (fun q : E × ℝ ↦ integrand B R q.1 (clip q.2)) (U ×ˢ (univ : Set ℝ)) := by
  let W := U ×ˢ (univ : Set ℝ)
  have hP : Continuous (fun q : E × ℝ ↦ pathMap R (clip q.2)) := continuous_clip_path R
  have hX : Continuous (fun q : E × ℝ ↦ pathMap R (clip q.2) q.1) :=
    hP.clm_apply continuous_fst
  have hMap : MapsTo (fun q : E × ℝ ↦ pathMap R (clip q.2) q.1) W U :=
    fun q hq ↦ hU q.1 hq.1 _ (clip_mem q.2)
  have hM : Continuous (fun q : E × ℝ ↦ move R q.1) := (move R).continuous.comp continuous_fst
  exact ((hB.comp hX.continuousOn hMap).clm_apply hM.continuousOn).clm_comp hP.continuousOn

private theorem continuousOn_clip_derivative {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hU : IsOpen U) (hS : HomotopyStable R U)
    (hB : ContDiffOn ℝ 1 B U) :
    ContinuousOn (fun q : E × ℝ ↦ derivativeIntegrand B R q.1 (clip q.2))
      (U ×ˢ (univ : Set ℝ)) := by
  let W := U ×ˢ (univ : Set ℝ)
  have hP : Continuous (fun q : E × ℝ ↦ pathMap R (clip q.2)) := continuous_clip_path R
  have hX : Continuous (fun q : E × ℝ ↦ pathMap R (clip q.2) q.1) :=
    hP.clm_apply continuous_fst
  have hMap : MapsTo (fun q : E × ℝ ↦ pathMap R (clip q.2) q.1) W U :=
    fun q hq ↦ hS q.1 hq.1 _ (clip_mem q.2)
  have hM : Continuous (fun q : E × ℝ ↦ move R q.1) := (move R).continuous.comp continuous_fst
  have hPpre := ((compL ℝ E E ℝ).flip).continuous.comp hP
  have hEval := (ContinuousLinearMap.apply ℝ (Dual E) (E := E)).continuous.comp hM
  have hDb := ((hB.continuousOn_fderiv_of_isOpen hU le_rfl).comp
    hX.continuousOn hMap).clm_comp hP.continuousOn
  have hBL := (hB.continuousOn.comp hX.continuousOn hMap).clm_comp
    (continuous_const : Continuous (fun _ : E × ℝ ↦ move R)).continuousOn
  letI : SeminormedAddCommGroup (BilinearForm E) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : IsTopologicalAddGroup (BilinearForm E) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  exact hPpre.continuousOn.clm_comp (hBL.add (hEval.continuousOn.clm_comp hDb))

omit [NormedSpace ℝ E] in
private theorem continuousOn_slice {V : Type*} [TopologicalSpace V] {U : Set E}
    (u : E × ℝ → V) (hu : ContinuousOn u (U ×ˢ (univ : Set ℝ)))
    (x : E) (hx : x ∈ U) : Continuous (fun t : ℝ ↦ u (x,t)) := by
  let q : ℝ → E × ℝ := fun t ↦ (x,t)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  exact ContinuousOn.comp_continuous (g := u) (f := q) hu hq (fun t ↦ ⟨hx,mem_univ t⟩)

private theorem derivative_integral_local {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U)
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

/-- Differentiate the true relative integral on an open, homotopy-stable
domain; neither an extension of the form nor smoothness off the domain is used. -/
theorem hasFDerivAt_oneFormOn {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hU : IsOpen U) (hS : HomotopyStable R U)
    (hB : ContDiffOn ℝ 1 B U) (x : E) (hx : x ∈ U) :
    HasFDerivAt (oneForm B R) (∫ t in (0 : ℝ)..1, derivativeIntegrand B R x t) x := by
  letI : NormedAddCommGroup (E →L[ℝ] Dual E) := ContinuousLinearMap.toNormedAddCommGroup
  let F (y : E) (t : ℝ) := integrand B R y (clip t)
  let D (y : E) (t : ℝ) := derivativeIntegrand B R y (clip t)
  have hF (y : E) (hy : y ∈ U) : Continuous (F y) :=
    continuousOn_slice (fun q : E × ℝ ↦ F q.1 q.2)
      (continuousOn_clip_integrand B R hS hB.continuousOn) y hy
  have hD : ContinuousOn (fun q : E × ℝ ↦ D q.1 q.2) (U ×ˢ (univ : Set ℝ)) :=
    continuousOn_clip_derivative B R hU hS hB
  have hD₁ (y : E) (hy : y ∈ U) (t : ℝ) :
      HasFDerivAt (fun z ↦ F z t) (D y t) y := by
    have hy' := hS y hy (clip t) (clip_mem t)
    exact hasFDerivAt_integrand B R y (clip t)
      ((hB.differentiableOn one_ne_zero _ hy').differentiableAt (hU.mem_nhds hy'))
  have haux := derivative_integral_local hU F D hF hD hD₁ x hx
  have heF : (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) = oneForm B R :=
    funext fun y ↦ clip_integral (integrand B R y)
  rw [heF, show (∫ t in (0 : ℝ)..1, D x t) =
      ∫ t in (0 : ℝ)..1, derivativeIntegrand B R x t from clip_integral _] at haux
  exact haux

omit [NormedSpace ℝ E] in
private theorem continuousOn_parametric_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E}
    (D : E → ℝ → V)
    (hD : ContinuousOn (fun q : E × ℝ ↦ D q.1 q.2) (U ×ˢ (univ : Set ℝ))) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, D x t) U := by
  let g (x : U) (t : ℝ) := D x.1 t
  let q (x : U × ℝ) : E × ℝ := (x.1.1,x.2)
  have hq : Continuous q :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hg : Continuous (Function.uncurry g) :=
    ContinuousOn.comp_continuous
      (g := fun p : E × ℝ ↦ D p.1 p.2) (f := q) hD hq
      (fun p ↦ ⟨p.1.property,mem_univ p.2⟩)
  exact continuousOn_iff_continuous_restrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1)

set_option maxHeartbeats 220000 in
/-- The actual relative primitive has continuous first derivative on the
open strip, from joint derivative continuity under the compact interval. -/
theorem contDiffOn_oneForm {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hU : IsOpen U) (hS : HomotopyStable R U)
    (hB : ContDiffOn ℝ 1 B U) : ContDiffOn ℝ 1 (oneForm B R) U := by
  letI : NormedAddCommGroup (E →L[ℝ] Dual E) := ContinuousLinearMap.toNormedAddCommGroup
  let D (p : E) (t : ℝ) := derivativeIntegrand B R p (clip t)
  have hJ := continuousOn_parametric_integral D (continuousOn_clip_derivative B R hU hS hB)
  have hf (x : E) (hx : x ∈ U) :
      HasFDerivAt (oneForm B R) (∫ t in (0 : ℝ)..1, derivativeIntegrand B R x t) x :=
    hasFDerivAt_oneFormOn B R hU hS hB x hx
  have he : EqOn (fderiv ℝ (oneForm B R)) (fun x ↦ ∫ t in (0 : ℝ)..1, D x t) U :=
    fun x hx ↦ (hf x hx).fderiv.trans (clip_integral (derivativeIntegrand B R x)).symm
  have hCont : ContinuousOn (fderiv ℝ (oneForm B R)) U := hJ.congr he
  have hDiff : DifferentiableOn ℝ (oneForm B R) U :=
    fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt
  change ContDiffOn ℝ (0+1) (oneForm B R) U
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
    ⟨hDiff,by simp,contDiffOn_zero.mpr hCont⟩

/-- The exact relative chain-homotopy identity on the open domain. -/
theorem fderiv_oneForm_alternationOn {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hU : IsOpen U) (hS : HomotopyStable R U)
    (hB : ContDiffOn ℝ 1 B U) (hskew : ∀ y ∈ U, ∀ a b, B y a b = -B y b a)
    (hclosed : ∀ y ∈ U, ∀ a b c, fderiv ℝ B y a b c + fderiv ℝ B y b c a +
      fderiv ℝ B y c a b = 0) (x : E) (hx : x ∈ U) (a b : E) :
    fderiv ℝ (oneForm B R) x a b - fderiv ℝ (oneForm B R) x b a =
      B x a b - B (R x) (R a) (R b) := by
  let D (t : ℝ) := derivativeIntegrand B R x (clip t)
  have hd : Continuous D := continuousOn_slice
    (fun q : E × ℝ ↦ derivativeIntegrand B R q.1 (clip q.2))
    (continuousOn_clip_derivative B R hU hS hB) x hx
  have ha (w : E) : Continuous (fun t ↦ D t w) :=
    (ContinuousLinearMap.apply ℝ (Dual E) w).continuous.comp hd
  have hab : Continuous (fun t ↦ D t a b) :=
    (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp (ha a)
  have hba : Continuous (fun t ↦ D t b a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp (ha b)
  let F (t : ℝ) := D t a b - D t b a
  have hF : Continuous F := hab.sub hba
  rw [(hasFDerivAt_oneFormOn B R hU hS hB x hx).fderiv,
    ← clip_integral (derivativeIntegrand B R x)]
  change (∫ t in (0 : ℝ)..1, D t) a b - (∫ t in (0 : ℝ)..1, D t) b a = _
  have he (j k : E) : (∫ t in (0 : ℝ)..1, D t) j k = ∫ t in (0 : ℝ)..1, D t j k := by
    have h : (∫ t in (0 : ℝ)..1, D t) j = ∫ t in (0 : ℝ)..1, D t j :=
      ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable 0 1) j
    rw [h]
    exact ContinuousLinearMap.intervalIntegral_apply
      ((ha j).intervalIntegrable 0 1) k
  rw [he a b, he b a, ← intervalIntegral.integral_sub
    (hab.intervalIntegrable 0 1) (hba.intervalIntegrable 0 1)]
  change (∫ t in (0 : ℝ)..1, F t) = _
  have hFTC (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt
      (fun s ↦ B (pathMap R s x) (pathMap R s a) (pathMap R s b)) (F t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have htU := hS x hx t ht
    have hdifft := (hB.differentiableOn one_ne_zero _ htU).differentiableAt (hU.mem_nhds htU)
    dsimp only [F,D]
    have hNear : ∀ᶠ y in 𝓝 (pathMap R t x), y ∈ U := hU.mem_nhds htU
    rw [clip_eq ht,derivativeIntegrand_alternation B R x a b t hdifft
      (hNear.mono (fun y hy ↦ hskew y hy)) (hclosed _ htU)]
    exact hasDerivAt_pullbackPath B R x a b t hdifft
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC (hF.intervalIntegrable 0 1)]
  simp

/-- Genuine zero-strip (U\times(-\varepsilon,\varepsilon)) stability;
no convexity of the base patch is needed. -/
theorem realCylinder_homotopyStable (U : Set E) (ε : ℝ) :
    HomotopyStable zeroLevelProjection (U ×ˢ Ioo (-ε) ε) := by
  intro x hx t ht
  have hz : |x.2| < ε := abs_lt.mpr hx.2
  have hT : |t * x.2| < ε := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hz
  refine ⟨?_,?_⟩
  · simpa [pathMap,move] using hx.1
  · simpa [pathMap,move] using (abs_lt.mp hT)

/-- The relative correction annihilates a generator tangent to the base
when the difference form annihilates it along the entire normal segment,
as for the common moment coordinate in the reduction model. -/
theorem oneForm_horizontalOn {U : Set E}
    (B : E → BilinearForm E) (R : End E) (hS : HomotopyStable R U)
    (hB : ContinuousOn B U) (x : E) (hx : x ∈ U) (a : E) (ha : R a = a)
    (horiz : ∀ t ∈ Icc (0 : ℝ) 1, B (pathMap R t x) (move R x) a = 0) :
    oneForm B R x a = 0 := by
  let F (t : ℝ) := integrand B R x (clip t)
  have hF : Continuous F := continuousOn_slice
    (fun q : E × ℝ ↦ integrand B R q.1 (clip q.2))
    (continuousOn_clip_integrand B R hS hB) x hx
  have hfix (t : ℝ) : pathMap R t a = a := by simp [pathMap,move,ha]
  have hz : (fun t ↦ F t a) = 0 := by
    funext t
    change B (pathMap R (clip t) x) (move R x) (pathMap R (clip t) a) = 0
    rw [hfix]
    exact horiz _ (clip_mem t)
  unfold oneForm
  rw [← clip_integral (integrand B R x)]
  change (∫ t in (0 : ℝ)..1, F t) a = _
  rw [ContinuousLinearMap.intervalIntegral_apply (hF.intervalIntegrable 0 1) a, hz]
  exact intervalIntegral.integral_zero

/-- The Moser vector obtained from the actual inverse symplectic duality. -/
def relativeMoserVector (Ω : E ≃L[ℝ] Dual E) (α : Dual E) : E := -Ω.symm α

/-- For the book's sign (dμ=ι_XΩ), a horizontal correction gives a
Moser vector with exactly zero moment derivative. -/
theorem relativeMoserVector_moment_derivative_zero
    (Ω : E ≃L[ℝ] Dual E) (α dμ : Dual E) (X : E)
    (hΩ : ∀ a b, Ω a b = -Ω b a) (hμ : Ω X = dμ) (hα : α X = 0) :
    dμ (relativeMoserVector Ω α) = 0 := by
  have he : Ω (relativeMoserVector Ω α) = -α := by
    simp [relativeMoserVector]
  calc
    dμ (relativeMoserVector Ω α) = Ω X (relativeMoserVector Ω α) :=
      (congrArg (fun L : Dual E ↦ L (relativeMoserVector Ω α)) hμ).symm
    _ = -Ω (relativeMoserVector Ω α) X := hΩ _ _
    _ = 0 := by simp [he,hα]

end NativeRelativeFormHomotopy

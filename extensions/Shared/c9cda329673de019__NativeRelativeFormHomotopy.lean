import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! §30.2, Lemma 30.6: the relative homotopy underlying the comparison
of closed 2-forms with the same restriction on the full zero level.
Unlike point-centered radial contraction this retains every point fixed
by a projection, and the primitive vanishes there as a full covector. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Interval
namespace NativeRelativeFormHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev BilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] Dual E

def move (R : End E) : End E := ContinuousLinearMap.id ℝ E - R

def pathMap (R : End E) (t : ℝ) : End E := R + t • move R

@[simp] theorem pathMap_zero (R : End E) : pathMap R 0 = R := by simp [pathMap]

@[simp] theorem pathMap_one (R : End E) : pathMap R 1 = ContinuousLinearMap.id ℝ E := by
  simp [pathMap, move, add_sub_cancel]

def integrand (B : E → BilinearForm E) (R : End E) (x : E) (t : ℝ) : Dual E :=
  (B (pathMap R t x) (move R x)).comp (pathMap R t)

def oneForm (B : E → BilinearForm E) (R : End E) (x : E) : Dual E :=
  ∫ t in (0 : ℝ)..1, integrand B R x t

/-- A relative homotopy primitive vanishes as a full covector on the
full fixed locus of the reference retraction, not just tangent there. -/
theorem oneForm_eq_zero_of_fixed (B : E → BilinearForm E) (R : End E)
    (x : E) (hx : R x = x) : oneForm B R x = 0 := by
  have hM : move R x = 0 := by simp [move, hx]
  simp [oneForm, integrand, hM]

def derivativeIntegrand (B : E → BilinearForm E) (R : End E) (x : E) (t : ℝ) :
    E →L[ℝ] Dual E :=
  let P := pathMap R t
  let M := move R
  ((compL ℝ E E ℝ).flip P).comp (((B (P x)).comp M) +
    (ContinuousLinearMap.apply ℝ (Dual E) (M x)).comp ((fderiv ℝ B (P x)).comp P))

theorem derivativeIntegrand_apply (B : E → BilinearForm E)
    (R : End E) (x a b : E) (t : ℝ) :
    derivativeIntegrand B R x t a b =
      B (pathMap R t x) (move R a) (pathMap R t b) +
      fderiv ℝ B (pathMap R t x) (pathMap R t a) (move R x) (pathMap R t b) := by
  simp only [derivativeIntegrand, comp_apply, flip_apply, compL_apply, add_apply, apply_apply]

private theorem hasFDerivAt_precompose_end
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : End E) (f : E → V) (D : E →L[ℝ] V) (x : E)
    (hf : HasFDerivAt f D (P x)) :
    HasFDerivAt (fun y ↦ f (P y)) (D.comp P) x := by
  change HasFDerivAt (f ∘ (P : E → E)) (D.comp P) x
  exact HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E) (G := V)
    (f := (P : E → E)) (f' := P) (g := f) (g' := D) x hf P.hasFDerivAt

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_integrand (B : E → BilinearForm E) (R : End E)
    (x : E) (t : ℝ) (hB : DifferentiableAt ℝ B (pathMap R t x)) :
    HasFDerivAt (fun y : E ↦ integrand B R y t) (derivativeIntegrand B R x t) x := by
  let P : End E := pathMap R t
  let M : End E := move R
  let C : E →L[ℝ] BilinearForm E := fderiv ℝ B (P x)
  let post : Dual E →L[ℝ] Dual E := (compL ℝ E E ℝ).flip P
  have hB' : HasFDerivAt B C (P x) := by
    simpa only [C,P] using hB.hasFDerivAt
  have hBP : HasFDerivAt (fun y : E ↦ B (P y)) (C.comp P) x :=
    hasFDerivAt_precompose_end (V := BilinearForm E) P B C x hB'
  have hM : HasFDerivAt (fun y : E ↦ M y) M x := M.hasFDerivAt
  have hC : HasFDerivAt (fun y : E ↦ B (P y) (M y))
      ((B (P x)).comp M + (C.comp P).flip (M x)) x := hBP.clm_apply hM
  have hpost : HasFDerivAt (fun l : Dual E ↦ post l) post (B (P x) (M x)) :=
    post.hasFDerivAt
  have he : post.comp ((B (P x)).comp M + (C.comp P).flip (M x)) =
      derivativeIntegrand B R x t := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp only [derivativeIntegrand_apply,comp_apply,add_apply,flip_apply,
      post, compL_apply]
    rfl
  change HasFDerivAt (fun y : E ↦ post (B (P y) (M y))) (derivativeIntegrand B R x t) x
  rw [← he]
  exact hpost.comp x hC

private theorem continuous_pathMap (R : End E) :
    Continuous (pathMap R) := by
  unfold pathMap
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem continuous_integrand (B : E → BilinearForm E) (R : End E) (hB : Continuous B) :
    Continuous (fun q : E × ℝ ↦ integrand B R q.1 q.2) := by
  have hP : Continuous (fun q : E × ℝ ↦ pathMap R q.2) :=
    (continuous_pathMap R).comp continuous_snd
  have hX : Continuous (fun q : E × ℝ ↦ pathMap R q.2 q.1) :=
    hP.clm_apply continuous_fst
  have hM : Continuous (fun q : E × ℝ ↦ move R q.1) := (move R).continuous.comp continuous_fst
  exact ((hB.comp hX).clm_apply hM).clm_comp hP

theorem continuous_derivativeIntegrand (B : E → BilinearForm E) (R : End E)
    (hB : ContDiff ℝ 1 B) :
    Continuous (fun q : E × ℝ ↦ derivativeIntegrand B R q.1 q.2) := by
  have hP : Continuous (fun q : E × ℝ ↦ pathMap R q.2) :=
    (continuous_pathMap R).comp continuous_snd
  have hX : Continuous (fun q : E × ℝ ↦ pathMap R q.2 q.1) :=
    hP.clm_apply continuous_fst
  have hM : Continuous (fun q : E × ℝ ↦ move R q.1) := (move R).continuous.comp continuous_fst
  have hPpre := ((compL ℝ E E ℝ).flip).continuous.comp hP
  have hEval := (ContinuousLinearMap.apply ℝ (Dual E) (E := E)).continuous.comp hM
  have hDb := ((hB.continuous_fderiv one_ne_zero).comp hX).clm_comp hP
  have hBL := (hB.continuous.comp hX).clm_comp
    (continuous_const : Continuous (fun _ : E × ℝ ↦ move R))
  exact hPpre.clm_comp (hBL.add (hEval.clm_comp hDb))

/-- Generic dominated differentiation on the unit interval with a joint
continuous derivative, isolated to keep the operator elaboration local. -/
private theorem hasFDerivAt_interval_of_continuousDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → ℝ → V) (D : E → ℝ → E →L[ℝ] V)
    (hF : ∀ y, Continuous (F y)) (hD : Continuous (fun q : E × ℝ ↦ D q.1 q.2))
    (hDeriv : ∀ y t, HasFDerivAt (fun z ↦ F z t) (D y t) y) (x : E) :
    HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, D x t) x := by
  have hD' : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨bound,hbound⟩ := (hI.image hD'.norm).bddAbove
  let O := {q : E × ℝ | ‖D q.1 q.2‖ < bound + 1}
  have hO : IsOpen O := isOpen_lt hD.norm continuous_const
  have hline : ({x} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have hy' : y = x := mem_singleton_iff.mp hy
    subst y
    exact (hbound (mem_image_of_mem _ ht)).trans_lt (lt_add_one _)
  obtain ⟨U,V,hU,_,hxU,hIV,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hI hO hline
  have hUt : U ∈ 𝓝 x := hU.mem_nhds (hxU (mem_singleton x))
  have hae : ∀ᵐ t ∂(volume.restrict (Ι (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 := by
    apply (ae_restrict_mem measurableSet_uIoc).mono
    intro t ht
    rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    exact uIoc_subset_uIcc ht
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (μ := volume) (F := F) (F' := D) (a := 0) (b := 1)
      (bound := fun _ ↦ bound + 1) (x₀ := x) (s := U) hUt ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable
  · exact (hF x).intervalIntegrable 0 1
  · exact hD'.aestronglyMeasurable
  · filter_upwards [hae] with t ht y hy
    have hh : (y,t) ∈ O := hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,hIV ht⟩)
    change ‖D y t‖ < bound + 1 at hh
    exact hh.le
  · exact continuous_const.intervalIntegrable 0 1
  · exact Eventually.of_forall fun t y _ ↦ hDeriv y t

/-- The Fréchet derivative of the true Banach-valued relative integral,
obtained by compact normal-segment domination. -/
theorem hasFDerivAt_oneForm (B : E → BilinearForm E) (R : End E)
    (hB : ContDiff ℝ 1 B) (x : E) :
    HasFDerivAt (oneForm B R) (∫ t in (0 : ℝ)..1, derivativeIntegrand B R x t) x := by
  letI : NormedAddCommGroup (E →L[ℝ] Dual E) := ContinuousLinearMap.toNormedAddCommGroup
  have hF (y : E) : Continuous (integrand B R y) :=
    (continuous_integrand B R hB.continuous).comp (continuous_const.prodMk continuous_id)
  exact hasFDerivAt_interval_of_continuousDeriv (integrand B R) (derivativeIntegrand B R)
    hF (continuous_derivativeIntegrand B R hB)
    (fun y t ↦ hasFDerivAt_integrand B R y t (hB.differentiable one_ne_zero _)) x

end NativeRelativeFormHomotopy

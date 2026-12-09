import NativeRelativeFormHomotopy

/-! Relative Poincaré homotopy for the actual closed difference form in a
linear-cylinder model of the zero level, Cannas da Silva Lemma 30.6.
This is the differential-form step; no ambient collar or flow is inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Interval
namespace NativeRelativeFormHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_eval_const (B : E → BilinearForm E) (x u v : E)
    (hB : DifferentiableAt ℝ B x) :
    HasFDerivAt (fun y ↦ B y u v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((ContinuousLinearMap.apply ℝ (Dual E) u).comp (fderiv ℝ B x))) x := by
  have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)
  have he :
      (B x u).comp (0 : E →L[ℝ] E) +
        ((B x).comp (0 : E →L[ℝ] E) + (fderiv ℝ B x).flip u).flip v =
      (ContinuousLinearMap.apply ℝ ℝ v).comp
        ((ContinuousLinearMap.apply ℝ (Dual E) u).comp (fderiv ℝ B x)) := by
    apply ContinuousLinearMap.ext
    intro a
    simp
  rw [he] at h
  exact h

private theorem derivative_skew_at (B : E → BilinearForm E) (x a u v : E)
    (hB : DifferentiableAt ℝ B x)
    (hskew : ∀ᶠ y in 𝓝 x, B y u v = -B y v u) :
    fderiv ℝ B x a u v = -fderiv ℝ B x a v u := by
  have hu := hasFDerivAt_eval_const B x u v hB
  have hv := (hasFDerivAt_eval_const B x v u hB).neg
  exact DFunLike.congr_fun (hu.unique (hv.congr_of_eventuallyEq hskew)) a

private theorem hasDerivAt_path (R : End E) (x : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ pathMap R r x) (move R x) t := by
  change HasDerivAt (fun r : ℝ ↦ R x + r • move R x) (move R x) t
  simpa using ((hasDerivAt_id t).smul_const (move R x)).const_add (R x)

private theorem hasFDerivAt_along_path
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (D : E →L[ℝ] V) (R : End E) (x : E) (t : ℝ)
    (h : HasFDerivAt f D (pathMap R t x)) :
    HasFDerivAt (fun s : ℝ ↦ f (pathMap R s x))
      (D.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (move R x))) t := by
  exact HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ) (F := E) (G := V)
    (f := fun s ↦ pathMap R s x) (g := f) (g' := D) t h
      (hasDerivAt_path R x t).hasFDerivAt

/-- Differentiate actual pullback of the 2-form along the linear homotopy,
including the variations of both tangent arguments. -/
theorem hasDerivAt_pullbackPath (B : E → BilinearForm E)
    (R : End E) (x a b : E) (t : ℝ) (hB : DifferentiableAt ℝ B (pathMap R t x)) :
    HasDerivAt (fun s ↦ B (pathMap R s x) (pathMap R s a) (pathMap R s b))
      (B (pathMap R t x) (pathMap R t a) (move R b) +
        (B (pathMap R t x) (move R a) (pathMap R t b) +
          fderiv ℝ B (pathMap R t x) (move R x) (pathMap R t a) (pathMap R t b))) t := by
  have hC := hasFDerivAt_along_path B (fderiv ℝ B (pathMap R t x)) R x t hB.hasFDerivAt
  have hA := hC.clm_apply (hasDerivAt_path R a t).hasFDerivAt
  have h := (hA.clm_apply (hasDerivAt_path R b t).hasFDerivAt).hasDerivAt
  simpa only [Function.comp_def, add_apply, comp_apply, flip_apply,
    smulRight_apply, id_apply, one_smul, toSpanSingleton_apply_one] using h

/-- The closedness equation changes the alternating derivative of the
integrand to a true derivative in the path parameter. -/
theorem derivativeIntegrand_alternation (B : E → BilinearForm E) (R : End E)
    (x a b : E) (t : ℝ) (hB : DifferentiableAt ℝ B (pathMap R t x))
    (hskew : ∀ᶠ y in 𝓝 (pathMap R t x), ∀ u v, B y u v = -B y v u)
    (hclosed : ∀ j k l, fderiv ℝ B (pathMap R t x) j k l +
      fderiv ℝ B (pathMap R t x) k l j + fderiv ℝ B (pathMap R t x) l j k = 0) :
    derivativeIntegrand B R x t a b - derivativeIntegrand B R x t b a =
      B (pathMap R t x) (pathMap R t a) (move R b) +
        (B (pathMap R t x) (move R a) (pathMap R t b) +
          fderiv ℝ B (pathMap R t x) (move R x) (pathMap R t a) (pathMap R t b)) := by
  let p := pathMap R t x
  let u := pathMap R t a
  let v := pathMap R t b
  let w := move R x
  have hC := hclosed u w v
  have hs₁ := derivative_skew_at B p w v u hB (hskew.mono (fun y hy ↦ hy v u))
  have hs₂ := derivative_skew_at B p v u w hB (hskew.mono (fun y hy ↦ hy u w))
  change fderiv ℝ B p u w v + fderiv ℝ B p w v u + fderiv ℝ B p v u w = 0 at hC
  rw [hs₁,hs₂] at hC
  rw [derivativeIntegrand_apply, derivativeIntegrand_apply]
  change B p (move R a) v + fderiv ℝ B p u w v -
      (B p (move R b) u + fderiv ℝ B p v w u) =
        B p u (move R b) + (B p (move R a) v + fderiv ℝ B p w u v)
  have hsk0 : ∀ j k, B p j k = -B p k j := mem_of_mem_nhds hskew
  rw [hsk0 (move R b) u]
  linarith

omit [NormedSpace ℝ E] in
private theorem continuous_fiber_at {V : Type*} [TopologicalSpace V]
    (u : E × ℝ → V) (hu : Continuous u) (x : E) :
    Continuous (fun t : ℝ ↦ u (x,t)) := by
  let q : ℝ → E × ℝ := fun t ↦ (x,t)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  exact Continuous.comp (f := q) (g := u) hu hq

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative primitive has exterior derivative
B − R*B, where the RHS uses the genuine continuous linear pullback. -/
theorem fderiv_oneForm_alternation (B : E → BilinearForm E) (R : End E)
    (hB : ContDiff ℝ 1 B) (hskew : ∀ x u v, B x u v = -B x v u)
    (hclosed : ∀ y a b c, fderiv ℝ B y a b c + fderiv ℝ B y b c a +
      fderiv ℝ B y c a b = 0)
    (x a b : E) :
    fderiv ℝ (oneForm B R) x a b - fderiv ℝ (oneForm B R) x b a =
      B x a b - B (R x) (R a) (R b) := by
  letI : NormedAddCommGroup (E →L[ℝ] Dual E) := ContinuousLinearMap.toNormedAddCommGroup
  let D : ℝ → E →L[ℝ] Dual E := derivativeIntegrand B R x
  let g : E × ℝ → E →L[ℝ] Dual E := fun q ↦ derivativeIntegrand B R q.1 q.2
  have hD : Continuous g := continuous_derivativeIntegrand B R hB
  have hd : Continuous D := continuous_fiber_at (V := E →L[ℝ] Dual E) g hD x
  have ha (w : E) : Continuous (fun t : ℝ ↦ D t w) :=
    (ContinuousLinearMap.apply ℝ (Dual E) w).continuous.comp hd
  have hab : Continuous (fun t : ℝ ↦ D t a b) :=
    (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp (ha a)
  have hba : Continuous (fun t : ℝ ↦ D t b a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp (ha b)
  let F (t : ℝ) := D t a b - D t b a
  have hF : Continuous F := hab.sub hba
  rw [(hasFDerivAt_oneForm B R hB x).fderiv]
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
  have hFTC (t : ℝ) : HasDerivAt
      (fun s ↦ B (pathMap R s x) (pathMap R s a) (pathMap R s b)) (F t) t := by
    dsimp only [F,D]
    have hdifft := hB.differentiable one_ne_zero (pathMap R t x)
    rw [derivativeIntegrand_alternation B R x a b t hdifft
      (Eventually.of_forall hskew) (hclosed (pathMap R t x))]
    exact hasDerivAt_pullbackPath B R x a b t hdifft
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hFTC t)
    (hF.intervalIntegrable 0 1)]
  simp

/-- Zero-section projection of the genuine linear cylinder. -/
def zeroLevelProjection : End (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod 0

@[simp] theorem zeroLevelProjection_apply (x : E × ℝ) :
    zeroLevelProjection x = (x.1,0) := rfl

/-- The difference of two closed forms agreeing on zero-level tangent
vectors admits a primitive with zero *full* covector on the zero level.
Here B is that actual difference in the linear-cylinder model. -/
theorem relative_cylinder_primitive (B : (E × ℝ) → BilinearForm (E × ℝ))
    (hB : ContDiff ℝ 1 B) (hskew : ∀ x u v, B x u v = -B x v u)
    (hclosed : ∀ y a b c, fderiv ℝ B y a b c + fderiv ℝ B y b c a +
      fderiv ℝ B y c a b = 0)
    (hzero : ∀ x u v : E, B (x,0) (u,0) (v,0) = 0) :
    (∀ x a b, fderiv ℝ (oneForm B zeroLevelProjection) x a b -
      fderiv ℝ (oneForm B zeroLevelProjection) x b a = B x a b) ∧
    (∀ x : E, oneForm B zeroLevelProjection (x,0) = 0) := by
  constructor
  · intro x a b
    rw [fderiv_oneForm_alternation B zeroLevelProjection hB hskew hclosed]
    simp [hzero]
  · intro x
    exact oneForm_eq_zero_of_fixed B zeroLevelProjection (x,0) rfl

end NativeRelativeFormHomotopy

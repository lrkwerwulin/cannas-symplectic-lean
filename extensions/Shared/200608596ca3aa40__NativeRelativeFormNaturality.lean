import NativeRelativeFormHomotopy

/-! Relative primitive naturality along a true product collar, for the
chart transitions and circle action in Cannas da Silva, Lemma 30.6.
Actual pullback of both arguments is tracked at every normal-segment
point, including nonlinear changes of base coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped Interval
namespace NativeRelativeFormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual zero-section retraction for a product collar. -/
def collarZero : End (E × ℝ) := (ContinuousLinearMap.fst ℝ E ℝ).prod 0

@[simp] theorem collarZero_apply (q : E × ℝ) : collarZero q = (q.1,0) := rfl

@[simp] theorem move_collarZero (q : E × ℝ) : move collarZero q = (0,q.2) := by
  ext <;> simp [move]

@[simp] theorem pathMap_collarZero (q : E × ℝ) (t : ℝ) :
    pathMap collarZero t q = (q.1,t*q.2) := by
  ext <;> simp [pathMap,smul_eq_mul]

/-- Derivative of a genuine change of base times the identity in the
moment coordinate. It is unchanged along the normal segment. -/
def collarBlock (D : E →L[ℝ] F) : (E × ℝ) →L[ℝ] (F × ℝ) :=
  (D.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod (ContinuousLinearMap.snd ℝ E ℝ)

@[simp] theorem collarBlock_apply (D : E →L[ℝ] F) (q : E × ℝ) :
    collarBlock D q = (D q.1,q.2) := rfl

theorem hasFDerivAt_collar_map {f : E → F} {D : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f D x) (r : ℝ) :
    HasFDerivAt (fun q : E × ℝ ↦ (f q.1,q.2)) (collarBlock D) (x,r) := by
  have hfst : HasFDerivAt (fun q : E × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ E ℝ) (x,r) :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : E × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ E ℝ) (x,r) :=
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have h : HasFDerivAt (fun q : E × ℝ ↦ f q.1)
      (D.comp (ContinuousLinearMap.fst ℝ E ℝ)) (x,r) :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := E × ℝ) (F := E) (G := F) (x,r) hf hfst
  exact h.prodMk hsnd

/-- The integral primitive commutes exactly with the product change of
coordinates, assuming the actual tensor pullback at segment points.
Both integrability hypotheses hold for continuous forms on a collar. -/
theorem oneForm_collar_naturality
    (B : E × ℝ → BilinearForm (E × ℝ)) (C : F × ℝ → BilinearForm (F × ℝ))
    (f : E → F) (D : E →L[ℝ] F) (x : E) (r : ℝ) (v : E × ℝ)
    (hB : IntervalIntegrable (integrand B collarZero (x,r)) volume 0 1)
    (hC : IntervalIntegrable (integrand C collarZero (f x,r)) volume 0 1)
    (hPull : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : E × ℝ,
      B (x,t*r) a b = C (f x,t*r) (collarBlock D a) (collarBlock D b)) :
    oneForm B collarZero (x,r) v =
      oneForm C collarZero (f x,r) (collarBlock D v) := by
  unfold oneForm
  rw [ContinuousLinearMap.intervalIntegral_apply hB v,
    ContinuousLinearMap.intervalIntegral_apply hC (collarBlock D v)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change B (pathMap collarZero t (x,r)) (move collarZero (x,r)) (pathMap collarZero t v) =
    C (pathMap collarZero t (f x,r)) (move collarZero (f x,r))
      (pathMap collarZero t (collarBlock D v))
  simp only [pathMap_collarZero,move_collarZero,collarBlock_apply]
  simpa only [collarBlock_apply,map_zero] using hPull t ht (0,r) (v.1,t*v.2)

end NativeRelativeFormHomotopy

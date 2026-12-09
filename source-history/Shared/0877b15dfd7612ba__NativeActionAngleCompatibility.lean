import CannasHarness.NativeActionAnglePeriodic

noncomputable section
open Set Topology Filter

namespace CannasHarness.NativeDelzant

def momentAngleTransition {n : ℕ} (c d : Fin n → ℝ) (x : RealAngleLift n) : RealAngleLift n :=
  (x.1, (angleWindow d).symm (angleWindow c x.2))

def momentAngleShift {n : ℕ} (k : Fin n → ℤ) : RealAngleLift n :=
  (0, fun i => (k i : ℝ))

/-- All choices of integer on the coordinates are simultaneously constant
on an actual neighborhood of the source point. -/
theorem momentAngleTransition_eventually_add {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    ∃ k : Fin n → ℤ, momentAngleTransition c d =ᶠ[𝓝 x] fun y => y + momentAngleShift k := by
  have hi (i : Fin n) := phaseWindow_transition_eventually_translate (c i) (d i)
    (x.2 i) (ha i (mem_univ i)) (hb i (mem_univ i))
  choose k hk using hi
  refine ⟨k, ?_⟩
  have hp (i : Fin n) : Tendsto (fun y : RealAngleLift n => y.2 i) (𝓝 x) (𝓝 (x.2 i)) :=
    (((continuous_apply i).comp continuous_snd).continuousAt)
  have h : ∀ᶠ y : RealAngleLift n in 𝓝 x, ∀ i,
      (phaseWindow (d i)).symm (phaseWindow (c i) (y.2 i)) = y.2 i + (k i : ℝ) :=
    Filter.eventually_all.mpr fun i => (hp i).eventually (hk i)
  filter_upwards [h] with y hy
  apply Prod.ext
  · change y.1 = y.1 + 0
    exact (add_zero y.1).symm
  · exact funext hy

theorem momentAngleTransition_hasFDerivAt {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    HasFDerivAt (momentAngleTransition c d) (1 : RealAngleLift n →L[ℝ] RealAngleLift n) x := by
  obtain ⟨k, hk⟩ := momentAngleTransition_eventually_add c d x ha hb
  exact ((hasFDerivAt_id x).add_const (momentAngleShift k)).congr_of_eventuallyEq hk

theorem momentAngleTransition_fderiv {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    fderiv ℝ (momentAngleTransition c d) x = 1 :=
  (momentAngleTransition_hasFDerivAt c d x ha hb).fderiv

private theorem momentAngleShift_add_eq {n : ℕ} (x : RealAngleLift n) (k : Fin n → ℤ) :
    x + momentAngleShift k = (x.1, fun i => x.2 i + (k i : ℝ)) := by
  apply Prod.ext
  · exact add_zero x.1
  · rfl

theorem momentAngleTransition_lift_eq {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    actionAngleLift (momentAngleTransition c d x) = actionAngleLift x := by
  obtain ⟨k, hk⟩ := momentAngleTransition_eventually_add c d x ha hb
  rw [Filter.EventuallyEq.eq_of_nhds hk, momentAngleShift_add_eq]
  exact actionAngleLift_int_shift x k

theorem momentAngleTransition_lift_fderiv {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    (fderiv ℝ actionAngleLift (momentAngleTransition c d x)).comp
        (fderiv ℝ (momentAngleTransition c d) x) = fderiv ℝ actionAngleLift x := by
  obtain ⟨k, hk⟩ := momentAngleTransition_eventually_add c d x ha hb
  rw [momentAngleTransition_fderiv c d x ha hb]
  change fderiv ℝ actionAngleLift (momentAngleTransition c d x) = fderiv ℝ actionAngleLift x
  rw [Filter.EventuallyEq.eq_of_nhds hk, momentAngleShift_add_eq]
  exact actionAngleLift_fderiv_int_shift hx k

/-- In the actual periodic charts the pullback of the standard two-form
has the same value after applying the true coordinate-change derivative. -/
theorem standardOmega_periodic_compatible {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) (v u : RealAngleLift n) :
    let y := momentAngleTransition c d x
    let L := fderiv ℝ (momentAngleTransition c d) x
    standardOmega (fderiv ℝ actionAngleLift y (L v)) (fderiv ℝ actionAngleLift y (L u)) =
      standardOmega (fderiv ℝ actionAngleLift x v) (fderiv ℝ actionAngleLift x u) := by
  dsimp only
  have hy : momentAngleTransition c d x ∈ positiveLift n := hx
  rw [momentAngleTransition_fderiv c d x ha hb]
  change standardOmega (fderiv ℝ actionAngleLift (momentAngleTransition c d x) v)
      (fderiv ℝ actionAngleLift (momentAngleTransition c d x) u) = _
  rw [standardOmega_fderiv_actionAngle hy, standardOmega_fderiv_actionAngle hx]

end CannasHarness.NativeDelzant

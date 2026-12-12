import CannasHarness.Chapter18SignedPicardFixedBranch
import CannasHarness.Chapter18CompactPathIntegral
import CannasHarness.Chapter18CompactSuperposition

/-! Actual signed Picard segments on C([0,1],E). The available archived
signed-time argument is adapted to the newly re-proved compact-path
superposition, integral and actual zero-path-derivative Banach branch.
No old missing provider is imported or postulated. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Smooth.Ch18SignedPicardSegments
open Ch18CompactPathIntegral Ch18CompactSuperposition Ch18SignedPicardFixedBranch

section RescaledFlow

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

abbrev UnitInterval : Set ℝ := Icc (0 : ℝ) 1

/-- The actual constant-path continuous linear map. -/
def constPathL : E →L[ℝ] Path E := ContinuousLinearMap.const ℝ UnitTime

def zeroUnitTime : UnitTime := ⟨0, le_rfl,zero_le_one⟩
def oneUnitTime : UnitTime := ⟨1, zero_le_one,le_rfl⟩

/-- Signed end time is a parameter, not a time restriction.
Only the variable s inside the path is taken in the compact interval. -/
def signedPicard (X : E → E) (hX : Continuous X) :
    ((ℝ × E) × Path E) → Path E :=
  fun q => constPathL q.1.2 + q.1.1 • integralPathL (superpose X hX q.2)

omit [CompleteSpace E] in
theorem signedPicard_contDiff (X : E → E) (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (signedPicard X hX.continuous) := by
  have h0 : ContDiff ℝ ∞ (fun q : (ℝ × E) × Path E => constPathL q.1.2) :=
    (ContinuousLinearMap.contDiff (constPathL : E →L[ℝ] Path E)).comp contDiff_fst.snd
  have hJ : ContDiff ℝ ∞ (fun q : (ℝ × E) × Path E =>
      integralPathL (superpose X hX.continuous q.2)) :=
    (ContinuousLinearMap.contDiff (integralPathL : Path E →L[ℝ] Path E)).comp
      ((superpose_contDiff X hX).comp contDiff_snd)
  exact h0.add (contDiff_fst.fst.smul hJ)

omit [CompleteSpace E] in
theorem signedPicard_pathDerivativeAt_zero (X : E → E) (hX : ContDiff ℝ ∞ X)
    (x : E) (w : Path E) :
    (fderiv ℝ (signedPicard X hX.continuous) ((0,x),w)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × E) (Path E)) = 0 := by
  let Q : Path E → (ℝ × E) × Path E := fun u => ((0,x),u)
  have hQ : HasFDerivAt Q (ContinuousLinearMap.inr ℝ (ℝ × E) (Path E)) w :=
    (hasFDerivAt_const ((0,x) : ℝ × E) w).prodMk (hasFDerivAt_id w)
  have h := ((signedPicard_contDiff X hX).differentiable (by simp) ((0,x),w)).hasFDerivAt.comp w hQ
  have he : signedPicard X hX.continuous ∘ Q = fun _ : Path E => constPathL x := by
    funext a
    change constPathL x + (0 : ℝ) • integralPathL (superpose X hX.continuous a) = _
    rw [zero_smul,add_zero]
  rw [he] at h
  exact h.unique (hasFDerivAt_const (constPathL x : Path E) w)

/-- Every exact rescaled Picard path is the actual classical
within-interval curve with the signed rescaled vector field. -/
theorem signedPicard_eq_implies_ODE (X : E → E) (hX : Continuous X)
    (t : ℝ) (x : E) (u : Path E) (hu : signedPicard X hX ((t,x),u) = u) :
    extendPath u 0 = x ∧ ∀ s ∈ UnitInterval,
      HasDerivWithinAt (extendPath u) (t • X (extendPath u s)) UnitInterval s := by
  let v := superpose X hX u
  let g : ℝ → E := fun s => x + t • ∫ a in (0 : ℝ)..s, extendPath v a
  have hg (s : ℝ) (hs : s ∈ UnitInterval) : extendPath u s = g s := by
    let τ : UnitTime := ⟨s,hs⟩
    have H := congrArg (fun f : Path E => f τ) hu
    change x + t • integralPathL v τ = u τ at H
    rw [integralPathL_apply] at H
    exact (extendPath_of_mem u hs).trans H.symm
  refine ⟨(hg 0 zeroUnitTime.property).trans (by simp [g]),?_⟩
  intro s hs
  have hv : extendPath v s = X (extendPath u s) := by
    rw [extendPath_of_mem v hs,extendPath_of_mem u hs]
    rfl
  have hC := extendPath_continuous v
  have H := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 s)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have hD : HasDerivAt g (t • X (extendPath u s)) s := by
    rw [← hv]
    exact (H.const_smul t).const_add x
  exact hD.hasDerivWithinAt.congr_of_mem hg hs

/-- Actual two-sided small-end-time smooth branches for any smooth real
autonomous vector field, with no stationary value or derivative
assumption. These are actual rescaled ODE solutions in any given
open neighborhood of the starting point. -/
theorem exists_nonstationary_smoothPicardSegments
    (X : E → E) (hX : ContDiff ℝ ∞ X) (p : E)
    (U : Set E) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ N : Set (ℝ × E), IsOpen N ∧ ((0 : ℝ),p) ∈ N ∧ ∃ w : ℝ × E → Path E,
      w (0,p) = constPathL p ∧ ContDiffOn ℝ ∞ w N ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E => w z oneUnitTime) N ∧
      ∀ z ∈ N, signedPicard X hX.continuous (z,w z) = w z ∧
        extendPath (w z) 0 = z.2 ∧
        ∀ s ∈ UnitInterval, extendPath (w z) s ∈ U ∧
          HasDerivWithinAt (extendPath (w z)) (z.1 • X (extendPath (w z) s)) UnitInterval s := by
  let w₀ := (constPathL p : Path E)
  obtain ⟨A,hA,h0A,w,hw₀,hw,hW⟩ := exists_smooth_fixedBranch_of_pathDerivative_zero
    (signedPicard X hX.continuous) (signedPicard_contDiff X hX) ((0 : ℝ),p) w₀
    (by change w₀ + (0 : ℝ) • _ = w₀; rw [zero_smul,add_zero])
    (signedPicard_pathDerivativeAt_zero X hX p w₀)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  have hwAt : ContinuousAt w (0,p) := (hw (0,p) h0A).continuousWithinAt.continuousAt (hA.mem_nhds h0A)
  have hwN : w ⁻¹' ball w₀ ε ∈ 𝓝 ((0 : ℝ),p) := hwAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hw₀]; exact mem_ball_self hε))
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp (inter_mem (hA.mem_nhds h0A) hwN)
  let N := ball ((0 : ℝ),p) r
  have hNA : N ⊆ A := fun _ hz => (hrN hz).1
  have hwN' : ContDiffOn ℝ ∞ w N := hw.mono hNA
  let ev : Path E →L[ℝ] E := ContinuousMap.evalCLM ℝ oneUnitTime
  refine ⟨N,isOpen_ball,mem_ball_self hr,w,hw₀,hwN',
    ev.contDiff.comp_contDiffOn hwN',?_⟩
  intro z hz
  have hc := hW z (hNA hz)
  have hd := signedPicard_eq_implies_ODE X hX.continuous z.1 z.2 (w z) hc
  refine ⟨hc,hd.1,?_⟩
  intro s hs
  refine ⟨hεU ?_,hd.2 s hs⟩
  let τ : UnitTime := ⟨s,hs⟩
  have hb : ‖w z - w₀‖ < ε := by
    have h := (hrN hz).2
    change w z ∈ ball w₀ ε at h
    exact dist_eq_norm (w z) w₀ ▸ h
  rw [extendPath_of_mem (w z) hs]
  change dist (w z τ) p < ε
  rw [dist_eq_norm]
  exact (((w z - w₀).norm_coe_le_norm τ).trans_lt hb)

end RescaledFlow

end CannasHarness.Smooth.Ch18SignedPicardSegments

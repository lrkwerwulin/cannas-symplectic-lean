import CannasHarness.CodexAIGCChapter10ContactMoserSmoothPicardBranch
import CannasHarness.CodexAIGCChapter10ContactMoserSmoothPicardOperator

/-! Lemma 18.11 (Cannas, print p.110) requires the true joint
regularity of each nonstationary Hamiltonian time map. Regard the end
time itself as a Banach parameter: the Picard equation on the fixed
compact unit interval is w(s)=x+t∫₀ˢ X(w(u))du. The derivative in the
unknown path vanishes at t=0 even when X(x) is nonzero. An actual
smooth branch is constructed by the native Banach inverse function
theorem using the accepted Ch10 residual derivative; this is stronger
than postulating an already existing smooth or continuous branch.
The signed end time varies through zero. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section

open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Interval

namespace CannasHarness.Smooth.Ch18TimeParameterizedPicard

open Ch10ContactMoserSmoothPicardBranch Ch10ContactMoserSmoothPicardOperator
open Ch10ContactMoserIntervalPathIntegral Ch10ContactMoserCompactSuperposition

section Branch

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The actual fixed branch is constructed, not assumed. The norm
bound is required only at the given fixed point; continuity shrinks
the parameter neighborhood before reusing the smooth-branch result. -/
theorem exists_smooth_fixedBranch
    (T : P × X → X) (hT : ContDiff ℝ ∞ T) (p : P) (x : X)
    (h0 : T (p,x) = x)
    (hsmall : ‖(fderiv ℝ T (p,x)).comp (ContinuousLinearMap.inr ℝ P X)‖ < 1) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ w : P → X,
      w p = x ∧ ContDiffOn ℝ ∞ w U ∧ ∀ q ∈ U, T (q,w q) = w q := by
  let z : P × X := (p,x)
  let G : P × X → P × X := fun q => (q.1,q.2 - T q)
  let L := residualDerivative (fderiv ℝ T z)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_snd.sub hT)
  have hL : HasFDerivAt G L z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hT.differentiable (by simp) z).hasFDerivAt)
  have hLbij : Function.Bijective L := residualDerivative_bijective _ hsmall
  let M : (P × X) ≃L[ℝ] (P × X) :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLbij.1)
      (LinearMap.range_eq_top.mpr hLbij.2)
  have hM : (M : (P × X) →L[ℝ] (P × X)) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hGD : HasFDerivAt G (M : (P × X) →L[ℝ] (P × X)) z := hM.symm ▸ hL
  have hGAt : ContDiffAt ℝ ∞ G z := hG.contDiffAt
  let e := hGAt.toOpenPartialHomeomorph G hGD (by simp)
  have hz : z ∈ e.source := hGAt.mem_toOpenPartialHomeomorph_source hGD (by simp)
  have hEz : e z = (p,0) := by change (p,x - T (p,x)) = (p,0); rw [h0,sub_self]
  let j : P → P × X := fun q => (q,0)
  let U := j ⁻¹' e.target
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hU : IsOpen U := e.open_target.preimage hj
  have hpU : p ∈ U := by
    change ((p,0) : P × X) ∈ e.target
    rw [← hEz]
    exact e.map_source hz
  let w : P → X := fun q => (e.symm (j q)).2
  have hw₀ : w p = x := by
    change (e.symm (p,0)).2 = x
    rw [← hEz,e.left_inv hz]
  have hwCont : ContinuousOn w U :=
    (e.continuousOn_symm.comp hj.continuousOn (fun _ hq => hq)).snd
  have hwEq (q : P) (hq : q ∈ U) : T (q,w q) = w q := by
    let a := e.symm (j q)
    have he := e.right_inv hq
    change (a.1, a.2 - T a) = (q,0) at he
    have hA₁ : a.1 = q := congrArg (fun y : P × X => y.1) he
    have hA : a = (q,w q) := Prod.ext hA₁ rfl
    have hB : T a = a.2 := (sub_eq_zero.mp (congrArg Prod.snd he)).symm
    exact (congrArg T hA).symm.trans hB
  let d : P × X → ℝ := fun a => ‖(fderiv ℝ T a).comp (ContinuousLinearMap.inr ℝ P X)‖
  have hd : Continuous d :=
    (((hT.of_le (by simp) : ContDiff ℝ 1 T).continuous_fderiv one_ne_zero).clm_comp
      continuous_const).norm
  have hGraph : ContinuousAt (fun q : P => (q,w q)) p :=
    continuousAt_id.prodMk ((hwCont p hpU).continuousAt (hU.mem_nhds hpU))
  have hdW : ContinuousAt (fun q : P => d (q,w q)) p := hd.continuousAt.comp hGraph
  have hn : {q | d (q,w q) < 1} ∈ 𝓝 p :=
    hdW.preimage_mem_nhds (Iio_mem_nhds (by change d (p,w p) < 1; rw [hw₀]; exact hsmall))
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hpU) hn)
  let V := ball p r
  have hVU : V ⊆ U := fun _ hq => (hrSub hq).1
  refine ⟨V,isOpen_ball,mem_ball_self hr,w,hw₀,?_,fun q hq => hwEq q (hVU hq)⟩
  exact contDiffOn_of_smoothContracting_fixedBranch T hT isOpen_ball w
    (hwCont.mono hVU) (fun q hq => hwEq q (hVU hq)) (fun q hq => (hrSub hq).2)

end Branch

section RescaledFlow

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev UnitInterval : Set ℝ := Icc (0 : ℝ) 1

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
  obtain ⟨A,hA,h0A,w,hw₀,hw,hW⟩ := exists_smooth_fixedBranch
    (signedPicard X hX.continuous) (signedPicard_contDiff X hX) ((0 : ℝ),p) w₀
    (by change w₀ + (0 : ℝ) • _ = w₀; rw [zero_smul,add_zero])
    (by rw [signedPicard_pathDerivativeAt_zero X hX p w₀,norm_zero]; exact zero_lt_one)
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
end CannasHarness.Smooth.Ch18TimeParameterizedPicard

import CannasHarness.Chapter11HoferNativeGivenAsymptoticReebOrbit

/-! Elapsed time for a genuine Reeb-tangent loop can have zeros
and can reverse. The transported point along the inverse true
flow has zero native derivative; no invertible clock is needed.
A nonzero signed total action then gives a return. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferSliceLimit
open Ch27NativeCompactFlow Ch30ActualCircleCoupling
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod IE IR

private theorem native_curve_zero_mfderiv_eq_on_closed_unit (f : ℝ→M) (hC : Continuous f)
    (hF : ∀ t∈Ioo (0:ℝ) 1, MDifferentiableAt IR IE f t)
    (h0 : ∀ t∈Ioo (0:ℝ) 1, mfderiv IR IE f t=0) :
    ∀ t∈Icc (0:ℝ) 1,f t=f 0 := by
  let U : Set ℝ := Ioo 0 1
  have hLocal : IsLocallyConstant (fun t : U=>f t) := by
    refine (IsLocallyConstant.iff_exists_open _).2 ?_
    intro t
    let c := chartAt E (f t)
    let V := U∩f ⁻¹'c.source
    have hV : IsOpen V := isOpen_Ioo.inter (c.open_source.preimage hC)
    have htV : (t:ℝ)∈V := ⟨t.property,mem_chart_source E (f t)⟩
    obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hV t htV
    let B := Metric.ball (t:ℝ) δ
    let g := c∘f
    have htB : (t:ℝ)∈B := Metric.mem_ball_self hδ
    have hG (q : ℝ) (hq : q∈B) : MDifferentiableAt IR IE g q :=
      ((mdifferentiable_chart (I:=IE) (f t)).mdifferentiableAt (hBall hq).2).comp q (hF q (hBall hq).1)
    have hG0 (q : ℝ) (hq : q∈B) : fderiv ℝ g q=0 := by
      rw [←mfderiv_eq_fderiv]
      change mfderiv IR IE (c∘f) q=0
      rw [mfderiv_comp q ((mdifferentiable_chart (I:=IE) (f t)).mdifferentiableAt (hBall hq).2)
        (hF q (hBall hq).1),h0 q (hBall hq).1,ContinuousLinearMap.comp_zero]
      rfl
    refine ⟨Subtype.val ⁻¹'B,Metric.isOpen_ball.preimage continuous_subtype_val,htB,?_⟩
    intro q hq
    have hEQ : g q=g t := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (t:ℝ) δ).isPreconnected
      (fun y hy=>(hG y hy).differentiableAt.differentiableWithinAt)
      hG0 hq htB
    exact c.injOn (hBall hq).2 (hBall htB).2 hEQ
  letI : PreconnectedSpace U := Subtype.preconnectedSpace (convex_Ioo (0:ℝ) 1).isPreconnected
  let m : ℝ := 1/2
  have hm : m∈U := by constructor <;> norm_num [m]
  have hEq : U⊆{q : ℝ | f q=f m} :=
    fun q hq=>hLocal.apply_eq_of_preconnectedSpace ⟨q,hq⟩ ⟨m,hm⟩
  have hCl := closure_minimal hEq (isClosed_eq hC continuous_const)
  change closure (Ioo (0:ℝ) 1)⊆_ at hCl
  rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)] at hCl
  exact fun q hq=>(hCl hq).trans (hCl (show (0:ℝ)∈Icc 0 1 from by simp)).symm

/-- Even with a signed or stationary clock, the actual compact native
flow follows a given C¹ closed tangent curve through its literal elapsed
time. A nonzero signed total is therefore a true return time. -/
theorem actual_closed_signed_speed_curve_reparametrizes
    [CompactSpace M] [FiniteDimensional ℝ E]
    (R : SmoothVectorField E M) (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hSeam : γ 1=γ 0) (speed : ℝ→ℝ)
    (hC : ContinuousOn speed (Icc (0:ℝ) 1))
    (hV : ∀ x∈Icc (0:ℝ) 1,
      (show ℝ→L[ℝ]E from mfderiv IR IE γ x) (1:ℝ) =
        speed x • (show E from R.atPoint (γ x))) :
    ∃ η : ℝ→M, IsMIntegralCurve (I:=IE) η R.atPoint ∧
      Function.Periodic η (∫ t in (0:ℝ)..1, speed t) ∧ η 0=γ 0 ∧
      ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t, speed x) := by
  let cl : ℝ→ℝ := fun x=>max 0 (min 1 x)
  let v := speed∘cl
  have hc (x : ℝ) : cl x∈Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hvc : Continuous v := hC.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hc
  have hv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : v t=speed t := by
    change speed (max 0 (min 1 t))=speed t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let τ : ℝ→ℝ := fun t=>∫ x in (0:ℝ)..t, v x
  have hτ (t : ℝ) : HasDerivAt τ (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable _ _)
      hvc.aestronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt
  have hτDiff : Differentiable ℝ τ := fun t=>(hτ t).differentiableAt
  have hτC : Continuous τ := hτDiff.continuous
  have hτ0 : τ 0=0 := intervalIntegral.integral_same
  have hτseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : τ t=∫ x in (0:ℝ)..t, speed x :=
    intervalIntegral.integral_congr (fun x hx=>
      hv x (by rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1,hx.2.trans ht.2⟩))
  have hCompact : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨P,hP⟩ := actual_native_smooth_compactly_supported_complete_flow R hCompact
  let L : ℝ→L[ℝ]ℝ := 1
  let b : ℝ→M×ℝ := fun t=>(γ t,-τ t)
  let g : ℝ→M := P.eval∘b
  have hgC : Continuous g := P.joint.comp (hγ.continuous.prodMk hτC.neg)
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasMFDerivAt IR IE g t 0 := by
    let X : E := R.atPoint (γ t)
    let a := speed t
    have hp : t∈Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
    let A : ℝ→L[ℝ]E := L.smulRight (a • X)
    let C : ℝ→L[ℝ]ℝ := L.smulRight (-a)
    have hγD : (show ℝ→L[ℝ]E from mfderiv IR IE γ t)=A := by
      apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.smulRight_apply,show L 1=1 from rfl,one_smul]
      exact hV t hp
    have hγF : HasMFDerivAt IR IE γ t A := hγD ▸ (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    have hTime : HasDerivAt (fun s=>-τ s) (-a) t := by
      have h := (hτ t).neg
      rw [hv t hp] at h
      exact h
    have hb : HasMFDerivAt IR IT b t (A.prod C) :=
      hγF.prodMk hTime.hasFDerivAt.hasMFDerivAt
    let w : ℝ→ℝ := fun s=>a*(s-t)
    have hw0 : w t=0 := by simp [w]
    have hwD : HasDerivAt w a t := by
      simpa only [id,mul_one] using (((hasDerivAt_id t).sub_const t).const_mul a)
    let Y : ℝ→M := fun q=>P.eval (γ t,q)
    let z : ℝ→M×ℝ := fun s=>(Y (w s),-τ t-w s)
    have hY : HasMFDerivAt IR IE Y (w t) (L.smulRight X) := by
      rw [hw0]
      have hy := P.derivative (γ t) 0
      change HasMFDerivAt IR IE Y 0 (L.smulRight (show E from R.atPoint (P.eval (γ t,0)))) at hy
      rw [P.zero] at hy
      exact hy
    have hA : (L.smulRight X).comp (L.smulRight a)=A := by
      apply ContinuousLinearMap.ext_ring
      simp only [A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        show ∀ x : ℝ, L x=x from fun _=>rfl,one_smul]
    have hYw : HasMFDerivAt IR IE (Y∘w) t A :=
      hA ▸ (hY.comp t hwD.hasFDerivAt.hasMFDerivAt)
    have hzTime : HasDerivAt (fun s=>-τ t-w s) (-a) t := by
      exact hwD.const_sub (-τ t)
    have hz : HasMFDerivAt IR IT z t (A.prod C) :=
      hYw.prodMk hzTime.hasFDerivAt.hasMFDerivAt
    have hPoint : b t=z t := by simp [b,z,Y,hw0,P.zero]
    let D : (E×ℝ)→L[ℝ]E := mfderiv IT IE P.eval (b t)
    have hEval : HasMFDerivAt IT IE P.eval (b t) D :=
      (hP.mdifferentiableAt (by simp)).hasMFDerivAt
    have hEvalZ : HasMFDerivAt IT IE P.eval (z t) D := hPoint ▸ hEval
    have hRef : P.eval∘z=(fun _ : ℝ=>P.eval (γ t,-τ t)) := by
      funext s
      change P.eval (P.eval (γ t,w s),-τ t-w s)=_
      rw [←P.time_add,sub_add_cancel]
    have hCompose := hEvalZ.comp t hz
    rw [hRef] at hCompose
    have hZero : D.comp (A.prod C)=0 :=
      hCompose.mfderiv.symm.trans (hasMFDerivAt_const _ _).mfderiv
    exact hZero ▸ (hEval.comp t hb)
  have hg0 := native_curve_zero_mfderiv_eq_on_closed_unit g hgC
    (fun t ht=>(hd t ht).mdifferentiableAt) (fun t ht=>(hd t ht).mfderiv)
  have hgStart : g 0=γ 0 := by change P.eval (γ 0,-τ 0)=_; rw [hτ0,neg_zero,P.zero]
  let η : ℝ→M := fun t=>P.eval (γ 0,t)
  have hγexact (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ t=η (τ t) := by
    calc
      γ t=P.eval (γ t,τ t+ -τ t) := by rw [add_neg_cancel,P.zero]
      _=P.eval (g t,τ t) := P.time_add _ _ _
      _=η (τ t) := by rw [hg0 t ht,hgStart]
  have hReturn : η (τ 1)=γ 0 := (hγexact 1 (by simp)).symm.trans hSeam
  have hP' : Periodic η (τ 1) := fun t=>by
    change P.eval (γ 0,t+τ 1)=P.eval (γ 0,t)
    rw [P.time_add]
    exact congrArg (fun p=>P.eval (p,t)) hReturn
  refine ⟨η,P.derivative _,?_,P.zero _,?_⟩
  · rwa [hτseg 1 (by simp)] at hP'
  · intro t ht
    rw [←hτseg t ht]
    exact hγexact t ht

#print axioms actual_closed_signed_speed_curve_reparametrizes
end CannasHarness.Smooth.Ch11HoferSliceLimit

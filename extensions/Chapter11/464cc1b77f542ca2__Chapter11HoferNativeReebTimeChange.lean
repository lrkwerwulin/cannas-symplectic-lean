import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-! A genuine positive-time reparametrization of an already given
closed tangent curve. Compactness supplies a complete native flow,
not a closed curve. Speed bounds are required only on [0,1]. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferSliceLimit

/-- An actual everywhere-defined monotone change of clock that is
the primitive of the given speed on the required closed segment.
The derivative of its inverse is computed, not assumed. -/
structure PositiveSegmentClock (speed : ℝ→ℝ) where
  map : ℝ ≃o ℝ
  exact_on_segment : ∀ t∈Icc (0:ℝ) 1, map t=∫ x in (0:ℝ)..t, speed x
  inverse_deriv : ∀ q : ℝ, map.symm q∈Icc (0:ℝ) 1 →
    HasDerivAt map.symm (speed (map.symm q))⁻¹ q

/-- Extend the speed by clamping its argument; the new elapsed time
is strictly monotone, onto, and has the desired native inverse. -/
theorem actual_positive_segment_clock (speed : ℝ→ℝ)
    (hC : ContinuousOn speed (Icc (0:ℝ) 1)) (d : ℝ) (hD : 0<d)
    (hb : ∀ x∈Icc (0:ℝ) 1, d≤speed x) :
    Nonempty (PositiveSegmentClock speed) := by
  let cl : ℝ→ℝ := fun x=>max 0 (min 1 x)
  let v := speed ∘ cl
  have hc (x : ℝ) : cl x∈Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hv (x : ℝ) : d≤v x := hb _ (hc x)
  have heq (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : v x=speed x := by
    change speed (max 0 (min 1 x))=speed x
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have hCont : Continuous v :=
    hC.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  let τ : ℝ→ℝ := fun t=>∫ x in (0:ℝ)..t, v x
  have hτ (t : ℝ) : HasDerivAt τ (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
      hCont.aestronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  have hτDiff : Differentiable ℝ τ := fun x=>(hτ x).differentiableAt
  have hτCont : Continuous τ := hτDiff.continuous
  have hZero : τ 0=0 := intervalIntegral.integral_same
  have hStrict : StrictMono τ := strictMono_of_hasDerivAt_pos hτ (fun x=>hD.trans_le (hv x))
  have hM : Monotone (fun t=>τ t-d*t) := by
    refine monotone_of_hasDerivAt_nonneg (f':=fun t=>v t-d) ?_ (fun t=>sub_nonneg.mpr (hv t))
    intro t
    have hLin : HasDerivAt (fun y : ℝ=>d*y) d t := by
      simpa only [id,mul_one] using (hasDerivAt_id t).const_mul d
    change HasDerivAt (τ-(fun y : ℝ=>d*y)) (v t-d) t
    exact (hτ t).sub hLin
  have hLo (t : ℝ) (ht : t≤0) : τ t≤d*t := by
    have h := hM ht
    change τ t-d*t≤τ 0-d*0 at h
    rw [hZero,mul_zero,sub_zero] at h
    linarith
  have hHi (t : ℝ) (ht : 0≤t) : d*t≤τ t := by
    have h := hM ht
    change τ 0-d*0≤τ t-d*t at h
    rw [hZero,mul_zero,sub_zero] at h
    linarith
  have hSurj : Surjective τ := by
    intro q
    have hMul : d*(q/d)=q := by field_simp
    have h1 : ∃ t, τ t≤q := by
      refine ⟨min 0 (q/d),(hLo _ (min_le_left _ _)).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (min_le_right (0:ℝ) (q/d)) hD.le).trans_eq hMul
    have h2 : ∃ t, q≤τ t := by
      refine ⟨max 0 (q/d),?_⟩
      calc
        q=d*(q/d) := hMul.symm
        _≤d*max 0 (q/d) := mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le
        _≤τ _ := hHi _ (le_max_left _ _)
    exact mem_range_of_exists_le_of_exists_ge hτCont h1 h2
  let e := hStrict.orderIsoOfSurjective τ hSurj
  refine ⟨⟨e,?_,?_⟩⟩
  · intro t ht
    change (∫ x in (0:ℝ)..t, v x)=_
    refine intervalIntegral.integral_congr (fun r hr=>heq r ?_)
    rw [uIcc_of_le ht.1] at hr
    exact ⟨hr.1,hr.2.trans ht.2⟩
  · intro q hq
    have hDer : HasDerivAt (e : ℝ→ℝ) (speed (e.symm q)) (e.symm q) := by
      change HasDerivAt τ (speed (e.symm q)) (e.symm q)
      rw [← heq _ hq]
      exact hτ _
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hDer
      (ne_of_gt (hD.trans_le (hb _ hq))) (Eventually.of_forall e.apply_symm_apply)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
open Ch27NativeCompactFlow Ch30ActualCircleCoupling

/-- The given closed segment tangent to a positive multiple of
an actual native field is the corresponding segment of an actual
periodic integral curve, with its period the integrated speed.
The conclusion is not existence without the given closed segment. -/
theorem actual_closed_positive_speed_curve_reparametrizes
    (R : SmoothVectorField E M) (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hSeam : γ 1=γ 0) (speed : ℝ→ℝ)
    (hC : ContinuousOn speed (Icc (0:ℝ) 1)) (d : ℝ) (hD : 0<d)
    (hb : ∀ x∈Icc (0:ℝ) 1, d≤speed x)
    (hV : ∀ x∈Icc (0:ℝ) 1,
      (show ℝ→L[ℝ]E from mfderiv IR IE γ x) (1:ℝ) =
        speed x • (show E from R.atPoint (γ x))) :
    ∃ η : ℝ→M, (0 < ∫ t in (0:ℝ)..1, speed t) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η (∫ t in (0:ℝ)..1, speed t) ∧
      η 0=γ 0 ∧ ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t, speed x) := by
  obtain ⟨C⟩ := actual_positive_segment_clock speed hC d hD hb
  let τ := C.map
  let T := ∫ t in (0:ℝ)..1, speed t
  have h0 : τ 0=0 := by
    rw [C.exact_on_segment 0 (by simp),intervalIntegral.integral_same]
  have h1 : τ 1=T := C.exact_on_segment 1 (by simp)
  have hT : 0<T := by
    have h := τ.strictMono (show (0:ℝ)<1 from zero_lt_one)
    rwa [h0,h1] at h
  let ψ : ℝ→M := γ∘τ.symm
  have hψCont : Continuous ψ := hγ.continuous.comp τ.symm.continuous
  have hCurve : IsMIntegralCurveOn (I:=IE) ψ R.atPoint (Ioo 0 T) := by
    intro y hy
    let x := τ.symm y
    have hx : x∈Icc (0:ℝ) 1 := by
      constructor
      · apply τ.le_iff_le.mp
        rw [h0,τ.apply_symm_apply]
        exact hy.1.le
      · apply τ.le_iff_le.mp
        rw [h1,τ.apply_symm_apply]
        exact hy.2.le
    let L : ℝ→L[ℝ]ℝ := 1
    let X : E := R.atPoint (γ x)
    let D : ℝ→L[ℝ]E := mfderiv IR IE γ x
    have hL (a : ℝ) : L a=a := rfl
    have hVel : D=L.smulRight (speed x • X) := by
      apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.smulRight_apply,hL,one_smul]
      exact hV x hx
    have hγF : HasMFDerivAt IR IE γ x D := (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    have hinv : HasDerivAt τ.symm (speed x)⁻¹ y := C.inverse_deriv y hx
    let S : ℝ→L[ℝ]ℝ := L.smulRight (speed x)⁻¹
    have hi : HasMFDerivAt IR IR τ.symm y S := hinv.hasFDerivAt.hasMFDerivAt
    have hComp : HasMFDerivAt IR IE ψ y (D.comp S) := hγF.comp y hi
    have hn : speed x≠0 := ne_of_gt (hD.trans_le (hb x hx))
    have hCompD : D.comp S=L.smulRight X := by
      apply ContinuousLinearMap.ext_ring
      rw [hVel]
      simp only [S,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        hL,one_smul,smul_smul,inv_mul_cancel₀ hn]
    have hTrue : HasMFDerivAt IR IE ψ y (L.smulRight X) :=
      Eq.mp (congrArg (fun B : ℝ→L[ℝ]E=>HasMFDerivAt IR IE ψ y B) hCompD) hComp
    exact hTrue.hasMFDerivWithinAt
  have hK : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨P,_⟩ := actual_native_smooth_compactly_supported_complete_flow R hK
  let m := T/2
  have hm : m∈Ioo 0 T := ⟨half_pos hT,half_lt_self hT⟩
  let x := ψ m
  let ξ : ℝ→M := fun t=>P.eval (x,t-m)
  have hξ : IsMIntegralCurve (I:=IE) ξ R.atPoint := by
    have he : ξ=((fun t : ℝ=>P.eval (x,t)) ∘ fun t : ℝ=>t+ -m) := by
      funext t
      simp [ξ,Function.comp_apply,sub_eq_add_neg]
    rw [he]
    exact (P.derivative x).comp_add (-m)
  have hEq₀ : ψ m=ξ m := by
    change x=P.eval (x,m-m)
    rw [sub_self,P.zero]
  have hEq := actual_native_flow_eq_on_interval R ψ ξ 0 T m hm hCurve
    (hξ.isMIntegralCurveOn _) hEq₀
  have hClosed : IsClosed {t | ψ t=ξ t} :=
    isClosed_eq hψCont (P.joint.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
  have hI := closure_minimal hEq hClosed
  rw [closure_Ioo (ne_of_lt hT)] at hI
  have hz0 : τ.symm 0=0 := (congrArg τ.symm h0.symm).trans (τ.symm_apply_apply 0)
  have hzT : τ.symm T=1 := (congrArg τ.symm h1.symm).trans (τ.symm_apply_apply 1)
  have hLeft : P.eval (x,-m)=γ 0 := by
    have he := hI (left_mem_Icc.mpr hT.le)
    change γ (τ.symm 0)=P.eval (x,0-m) at he
    rw [hz0,zero_sub] at he
    exact he.symm
  have hRight : P.eval (x,T-m)=γ 0 := by
    have he := hI (right_mem_Icc.mpr hT.le)
    change γ (τ.symm T)=P.eval (x,T-m) at he
    rw [hzT,hSeam] at he
    exact he.symm
  let η : ℝ→M := fun t=>P.eval (γ 0,t)
  have hReturn : P.eval (γ 0,T)=γ 0 := by
    calc
      _ = P.eval (P.eval (x,-m),T) := by rw [hLeft]
      _ = P.eval (x,T-m) := by rw [sub_eq_add_neg,P.time_add]
      _ = _ := hRight
  have hPer : Function.Periodic η T := fun t=>by
    change P.eval (γ 0,t+T)=P.eval (γ 0,t)
    rw [P.time_add,hReturn]
  refine ⟨η,hT,P.derivative (γ 0),hPer,P.zero _,?_⟩
  intro t ht
  have he : τ t∈Icc 0 T := by
    have hLo := τ.monotone ht.1
    have hHi := τ.monotone ht.2
    rw [h0] at hLo
    rw [h1] at hHi
    exact ⟨hLo,hHi⟩
  have hOn : ψ (τ t)=ξ (τ t) := hI he
  calc
    γ t=ψ (τ t) := by change _=γ (τ.symm (τ t)); rw [τ.symm_apply_apply]
    _=ξ (τ t) := hOn
    _=η (τ t) := by
      change P.eval (x,τ t-m)=P.eval (γ 0,τ t)
      rw [sub_eq_add_neg,P.time_add,hLeft]
    _=_ := congrArg η (C.exact_on_segment t ht)

#print axioms actual_positive_segment_clock
#print axioms actual_closed_positive_speed_curve_reparametrizes
end CannasHarness.Smooth.Ch11HoferSliceLimit

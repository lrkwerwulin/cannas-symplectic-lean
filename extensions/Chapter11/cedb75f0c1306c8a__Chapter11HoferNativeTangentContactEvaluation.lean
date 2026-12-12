import CannasHarness.Chapter11HoferNativeSliceLimitTangent
import CannasHarness.Chapter11HoferNativeHalfCylinderActionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! True contact covector evaluation is jointly continuous on the
genuine tangent bundle. Under supplied native tangent convergence
and an eventual integrable bound, the signed action converges to
the integral of the actual longitudinal velocity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold Bundle MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferSliceLimit
open Ch11HoferEnergy
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeContactEvaluation (α : Form E M 1) (z : TB) : ℝ :=
  Form.eval₁ α z.proj z.2

/-- Literal smooth 1-form evaluation is continuous in the native
tangent topology, not a chartwise-continuous proxy. -/
theorem actual_native_contact_evaluation_continuous
    (α : Form E M 1) (hα : α.IsSmooth) :
    Continuous (nativeContactEvaluation α) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let p := z.proj
  let c := chartAt E p
  let e := trivializationAt E (TangentSpace IE) p
  let U := (fun q : TB=>q.proj) ⁻¹' c.source
  have hProj : Continuous (fun q : TB=>q.proj) :=
    FiberBundle.continuous_proj E (TangentSpace IE)
  have hOpen : IsOpen U := c.open_source.preimage hProj
  have hz : z∈U := mem_chart_source E p
  have heU : U=e.source := (TangentBundle.trivializationAt_source (I:=IE) p).symm
  have hBase : ContinuousOn (fun q : TB=>c q.proj) U :=
    c.continuousOn.comp hProj.continuousOn (fun _ hq=>hq)
  have hCoef : ContinuousOn (fun q : TB=>α.inChart p (c q.proj)) U :=
    (hα p).continuousOn.comp hBase (fun _ hq=>c.map_source hq)
  have hVector : ContinuousOn (fun q : TB=>(e q).2) U := by
    rw [heU]
    exact e.continuousOn.snd
  have hTuple : ContinuousOn (fun q : TB=>(![(e q).2] : Fin 1→E)) U := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    exact hVector
  have hEval : ContinuousOn (fun q : TB=>(α.inChart p (c q.proj)) ![(e q).2]) U :=
    fun q hq=>(hCoef q hq).eval (hTuple q hq)
  have hEq (q : TB) (hq : q∈U) :
      nativeContactEvaluation α q=(α.inChart p (c q.proj)) ![(e q).2] := by
    let x := q.proj
    have hx : x∈c.source := hq
    let D : E→L[ℝ]E := mfderiv IE IE c x
    let Di : E→L[ℝ]E := mfderiv IE IE c.symm (c x)
    have he : (e q).2 = D q.2 := by
      change (trivializationAt E (TangentSpace IE) p q).2 =
        (show E→L[ℝ]E from mfderiv IE IE (chartAt E p) x) q.2
      have hDiff := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hx
      rw [TangentBundle.trivializationAt_apply,mfderiv,if_pos hDiff]
      rfl
    have hDi : Di.comp D=ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hx
    have hv : Di (D q.2)=q.2 :=
      congrArg (fun L : E→L[ℝ]E=>L q.2) hDi
    change α x ![q.2] = α (c.symm (c x)) (fun i=>Di (![(e q).2] i))
    rw [c.left_inv hx,he]
    congr 1
    funext i
    fin_cases i
    exact hv.symm
  exact ((hEval.congr hEq) z hz).continuousAt (hOpen.mem_nhds hz)

theorem actual_native_curve_speed_continuous
    (α : Form E M 1) (hα : α.IsSmooth) (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ) :
    Continuous (nativeCurveLongitudinalSpeed α γ) :=
  (actual_native_contact_evaluation_continuous α hα).comp (nativeCurveUnitVelocity_continuous γ hγ)

/-- Actual dominated convergence of the genuine signed, real
contact action under supplied tangent convergence. Domination is
explicit and only needed along the given sequence. -/
theorem actual_native_slice_action_converges_to_limit_speed_integral
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (s : ℕ→ℝ) (hs : ∀ n,0<s n)
    (γ : ℝ→M)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun n=>nativeSliceUnitVelocity (E:=E) F.u (s n) t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)))
    (bound : ℝ→ℝ) (hBoundI : IntervalIntegrable bound volume (0:ℝ) 1)
    (hBound : ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1,
      ‖nativeContactEvaluation α (nativeSliceUnitVelocity F.u (s n) t)‖≤bound t) :
    Tendsto (fun n=>nativeHalfSliceAction α F.u (s n)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t)) := by
  let q : ℕ→ℝ→ℝ := fun n t=>nativeContactEvaluation α (nativeSliceUnitVelocity F.u (s n) t)
  have hq (n : ℕ) : Continuous (q n) := by
    have h := actual_hofer_open_cutoff_end_flux_continuous_slice α hα F.u F.smooth_u
      F.a F.smooth_a unitHoferCutoff.toFun unitHoferCutoff.smooth (s n) (hs n)
    have he : (fun t : ℝ=>nativePlaneCoefficient
        (actualCutoffPullback α F.u F.a unitHoferCutoff.toFun) domainT (s n,t))=q n := by
      funext t
      rw [actual_cutoff_plane_coefficient_eval]
      change 1 * q n t=q n t
      rw [one_mul]
    rw [←he]
    exact h
  have hL (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      Tendsto (fun n=>q n t) atTop (𝓝 (nativeCurveLongitudinalSpeed α γ t)) :=
    (actual_native_contact_evaluation_continuous α hα).continuousAt.tendsto.comp
      (hLim t (Ioc_subset_Icc_self ht))
  change Tendsto (fun n=>∫ t in (0:ℝ)..1,q n t) atTop _
  have hBound' : ∀ᶠ n in atTop, ∀ᵐ t ∂(volume : Measure ℝ),
      t∈uIoc (0:ℝ) 1 → ‖q n t‖≤bound t := by
    filter_upwards [hBound] with n hn
    exact Eventually.of_forall (fun t ht=>hn t (Ioc_subset_Icc_self (by
      simpa only [uIoc_of_le zero_le_one] using ht)))
  have hConverges : ∀ᵐ t ∂(volume : Measure ℝ), t∈uIoc (0:ℝ) 1 →
      Tendsto (fun n=>q n t) atTop (𝓝 (nativeCurveLongitudinalSpeed α γ t)) :=
    Eventually.of_forall (fun t ht=>hL t (by simpa only [uIoc_of_le zero_le_one] using ht))
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ:=volume) bound
    (Eventually.of_forall (fun n=>(hq n).aestronglyMeasurable)) hBound' hBoundI hConverges

#print axioms actual_native_contact_evaluation_continuous
#print axioms actual_native_curve_speed_continuous
#print axioms actual_native_slice_action_converges_to_limit_speed_integral
end CannasHarness.Smooth.Ch11HoferSliceLimit

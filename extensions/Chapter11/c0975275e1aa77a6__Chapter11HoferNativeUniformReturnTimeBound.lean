import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import CannasHarness.CodexAIGCContact
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Native Hofer support: the positive return times of the actual
Reeb trajectories are uniformly bounded away from zero on a
compact contact manifold. This uses original manifold derivatives,
local chart monotonicity, compactness, and native ODE uniqueness.
This is only a prerequisite, not existence of a previously unknown
trajectory and not a substitute for the finite-energy arguments. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 470000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11HoferNativeUniformReturnTimeBound
open Ch27NativeCompactFlow Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual coordinate velocity of the original integral curve,
also in a chart not centered at the point of the curve. -/
theorem actual_hofer_native_integral_curve_chart_velocity
    (V : SmoothVectorField E M) (p : M) (γ : ℝ→M)
    (hγ : IsMIntegralCurve (I:=IE) γ V.atPoint) (t : ℝ)
    (ht : γ t∈(extChartAt IE p).source) :
    HasDerivAt ((extChartAt IE p)∘γ)
      (actualNativePushedField V p (extChartAt IE p (γ t))) t := by
  have hc : γ t∈(chartAt E p).source := by
    simpa only [extChartAt_source] using ht
  let D : E→L[ℝ]E := mfderiv IE IE (chartAt E p) (γ t)
  let X : E := V.atPoint (γ t)
  let L : ℝ→L[ℝ]ℝ := 1
  have hD : HasMFDerivAt IR IE ((extChartAt IE p)∘γ) t (D.comp (L.smulRight X)) :=
    (hasMFDerivAt_extChartAt (I:=IE) hc).comp t (hγ t)
  have hScalar : (D.comp (L.smulRight X)) (1:ℝ)=D X := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      show L (1:ℝ)=1 from rfl,one_smul]
  have h' : HasDerivAt ((extChartAt IE p)∘γ)
      (mfderiv IE IE (chartAt E p) (γ t) (V.atPoint (γ t))) t := by
    have h : HasDerivAt ((extChartAt IE p)∘γ) ((D.comp (L.smulRight X)) (1:ℝ)) t :=
      hD.hasFDerivAt.hasDerivAt
    rw [hScalar] at h
    exact h
  rw [mfderiv_chartAt_eq_tangentCoordChange hc] at h'
  have hvel : actualNativePushedField V p (extChartAt IE p (γ t))=
      tangentCoordChange IE (γ t) p (γ t) (V.atPoint (γ t)) := by
    unfold actualNativePushedField
    rw [(extChartAt IE p).left_inv ht]
  rw [hvel]
  exact h'

/-- A single nonstationary center gives a common open patch and
positive short-time return exclusion for all points in the patch. -/
theorem actual_hofer_native_nonstationary_local_short_return_excluded
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (p : M) (hpV : V.atPoint p≠0) :
    ∃ U : Set M,IsOpen U ∧ p∈U ∧ ∃ ε>0,
      ∀ q∈U,∀ t : ℝ,0<t→t<ε→P.eval (q,t)≠q := by
  let e := extChartAt IE p
  let v : E := V.atPoint p
  have hv : v≠0 := hpV
  have hp : p∈e.source := mem_extChartAt_source p
  have he₀ : actualNativePushedField V p (e p)=v := by
    change tangentCoordChange IE (e.symm (e p)) p (e.symm (e p))
      (V.atPoint (e.symm (e p)))=v
    rw [e.left_inv hp]
    exact tangentCoordChange_self (I:=IE) (x:=p) (z:=p) hp
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let a : E→ℝ := fun y=>l (actualNativePushedField V p y)
  have ha : ContinuousOn a e.target :=
    l.continuous.comp_continuousOn (actual_native_pushed_field_contDiffOn_target V p).continuousOn
  let D : Set E := e.target∩a⁻¹' Ioi (0:ℝ)
  have hD : IsOpen D :=
    ha.isOpen_inter_preimage (isOpen_extChartAt_target p) isOpen_Ioi
  have he : e p∈D := by
    refine ⟨e.map_source hp,?_⟩
    change 0<l (actualNativePushedField V p (e p))
    rw [he₀,hl]
    exact norm_pos_iff.mpr hv
  let W : Set M := e.source∩e⁻¹'D
  have hW : IsOpen W :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hD
  have hpW : p∈W := ⟨hp,he⟩
  have hAt : P.eval (p,0)∈W := by rw [P.zero]; exact hpW
  have hPre : P.eval ⁻¹' W∈𝓝 (p,(0:ℝ)) :=
    P.joint.continuousAt.preimage_mem_nhds (hW.mem_nhds hAt)
  obtain ⟨U,I,hU,hpU,hI,h0I,hUI⟩ := mem_nhds_prod_iff'.mp hPre
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds h0I)
  refine ⟨U,hU,hpU,ε,hε,?_⟩
  intro q hq t ht htε
  let γ : ℝ→M := fun s=>P.eval (q,s)
  have hsW (s : ℝ) (hs : s∈Ioo (-ε) ε) : γ s∈W := by
    have hsB : s∈ball (0:ℝ) ε := by
      simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hs
    exact hUI (show (q,s)∈U×ˢI from ⟨hq,hBall hsB⟩)
  let g : ℝ→ℝ := fun s=>l (e (γ s))
  have hDer (s : ℝ) (hs : s∈Ioo (-ε) ε) : HasDerivAt g (a (e (γ s))) s :=
    l.hasFDerivAt.comp_hasDerivAt s
      (actual_hofer_native_integral_curve_chart_velocity V p γ (P.derivative q) s (hsW s hs).1)
  have hMono : StrictMonoOn g (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-ε) ε)
      (fun s hs=>(hDer s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' : s∈Ioo (-ε) ε := interior_subset hs
    rw [(hDer s hs').deriv]
    exact (hsW s hs').2.2
  have h0 : (0:ℝ)∈Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hT : t∈Ioo (-ε) ε := ⟨by linarith, htε⟩
  intro hRet
  have hEq : g t=g 0 :=
    congrArg (fun z : M=>l (e z)) (hRet.trans (P.zero q).symm)
  exact (hMono h0 hT ht).ne hEq.symm

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Every actual positive return time of ANY global integral curve
of the given nonsingular field is uniformly bounded below, on
the entire compact manifold. No flow is supplied to this theorem. -/
theorem actual_hofer_native_nonsingular_positive_return_times_lower_bound
    (V : SmoothVectorField E M) (hN : ∀p,V.atPoint p≠0) :
    ∃ δ>0,∀(γ : ℝ→M),IsMIntegralCurve (I:=IE) γ V.atPoint→
      ∀ T : ℝ,0<T→γ T=γ 0→δ≤T := by
  classical
  have hSupport : IsCompact (closure {p : M | V.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure
      (subset_univ _)
  obtain ⟨P,_⟩ := actual_native_smooth_compactly_supported_complete_flow V hSupport
  choose W hW hpW d hd hNo using fun p=>
    actual_hofer_native_nonstationary_local_short_return_excluded V P p (hN p)
  obtain ⟨T,hT⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover W hW
    (fun p _=>mem_iUnion.mpr ⟨p,hpW p⟩)
  let B := insert (1:ℝ) (T.image d)
  have hB : B.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := B.min' hB
  have hδ : 0<δ := by
    have hmem : δ∈B := B.min'_mem hB
    rcases Finset.mem_insert.mp hmem with h1|h2
    · exact h1.symm ▸ zero_lt_one
    · obtain ⟨p,_,hdp⟩ := Finset.mem_image.mp h2
      exact hdp ▸ hd p
  refine ⟨δ,hδ,?_⟩
  intro γ hγ t ht hRet
  by_contra! hShort
  have hm : γ 0∈⋃ p∈T,W p := hT (mem_univ _)
  obtain ⟨p,hp⟩ := mem_iUnion.mp hm
  obtain ⟨hpT,hpW'⟩ := mem_iUnion.mp hp
  have hδp : δ≤d p := B.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hpT,rfl⟩))
  have hAgree : γ=(fun s=>P.eval (γ 0,s)) :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (t₀:=0) (native_field_contMDiff_one V) hγ (P.derivative (γ 0)) (P.zero (γ 0)).symm
  have hRet' : P.eval (γ 0,t)=γ 0 := (congrFun hAgree t).symm.trans hRet
  exact hNo p (γ 0) hpW' t ht (hShort.trans_le hδp) hRet'

theorem actual_hofer_native_reeb_periods_have_positive_uniform_lower_bound
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) :
    ∃ δ>0,∀(γ : ℝ→M),IsMIntegralCurve (I:=IE) γ R.atPoint→
      ∀ T : ℝ,0<T→Periodic γ T→δ≤T := by
  have hN (p : M) : R.atPoint p≠0 := by
    intro hZero
    have h := (hR p).1
    rw [hZero] at h
    change α p (![0] : Fin 1→E)=1 at h
    have hz : α p (![0] : Fin 1→E)=0 := (α p).map_coord_zero 0 (by rfl)
    exact zero_ne_one (hz.symm.trans h)
  obtain ⟨δ,hδ,hBound⟩ := actual_hofer_native_nonsingular_positive_return_times_lower_bound R hN
  refine ⟨δ,hδ,?_⟩
  intro γ hγ T hT hPer
  apply hBound γ hγ T hT
  simpa only [zero_add] using hPer 0

#print axioms actual_hofer_native_integral_curve_chart_velocity
#print axioms actual_hofer_native_nonstationary_local_short_return_excluded
#print axioms actual_hofer_native_nonsingular_positive_return_times_lower_bound
#print axioms actual_hofer_native_reeb_periods_have_positive_uniform_lower_bound
end CannasHarness.Smooth.Ch11HoferNativeUniformReturnTimeBound

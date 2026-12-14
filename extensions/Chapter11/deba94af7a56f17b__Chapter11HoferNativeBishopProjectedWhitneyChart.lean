import CannasHarness.Chapter11HoferNativeBishopFarAffineWholePlaneC0
import CannasHarness.Chapter11HoferNativeControlledOpenBallChart

/-! A bounded left inverse of the true observed tangent, followed
by the existing controlled inverse function theorem in a native
chart, gives a genuine local smooth manifold chart. Its forward
map is literally the fixed linear projection of the observation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferNativeBoundary
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

def nativeBishopProjectedObservation (j : M→V) (p : M) (L : V→L[ℝ]E) (q : M) : E :=
  L (j q)-L (j p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_observed_tangent_bounded_left_inverse
    [FiniteDimensional ℝ V] (j : M→V) (p : M)
    (hInj : Injective (mfderiv IE IV j p)) :
    ∃ L : V→L[ℝ]E, L.comp (mfderiv IE IV j p)=ContinuousLinearMap.id ℝ E := by
  let D : E→L[ℝ]V := mfderiv IE IV j p
  obtain ⟨ℓ,hℓ⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hInj)
  refine ⟨LinearMap.toContinuousLinearMap ℓ,?_⟩
  ext v
  exact DFunLike.congr_fun hℓ v

/-- The source and target really are open sets of the original
manifold and its model. In particular this is not just a germ or
a local left inverse at a single derivative. -/
theorem actual_native_bishop_projected_Whitney_target_chart
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (p : M)
    (hInj : Injective (mfderiv IE IV j p)) :
    ∃ (L : V→L[ℝ]E) (Q : OpenPartialHomeomorph M E) (b : ℝ),0<b ∧
      L.comp (mfderiv IE IV j p)=ContinuousLinearMap.id ℝ E ∧
      p∈Q.source ∧ Q p=0 ∧
      EqOn Q (nativeBishopProjectedObservation j p L) Q.source ∧
      ContMDiffOn IE IE ∞ Q Q.source ∧ ContMDiffOn IE IE ∞ Q.symm Q.target ∧
      closedBall 0 b⊆Q.target := by
  obtain ⟨L,hL⟩ := native_bishop_observed_tangent_bounded_left_inverse j p hInj
  let c := chartAt E p
  let a := c p
  let T : OpenPartialHomeomorph E E := (Homeomorph.subRight a).toOpenPartialHomeomorph
  let e := c.trans T
  let s : E→E := fun x=>x+a
  let f := fun x : E=>nativeBishopProjectedObservation j p L (e.symm x)
  have hProj : ContMDiff IE IE ∞ (nativeBishopProjectedObservation j p L) := by
    exact (L.contMDiff.comp hj).sub contMDiff_const
  have hc : p∈c.source := mem_chart_source E p
  have ha : a∈c.target := c.map_source hc
  have hp : p∈e.source := ⟨hc,mem_univ _⟩
  have he0 : e p=0 := sub_self _
  have h0 : (0:E)∈e.target := he0 ▸ e.map_source hp
  have hES0 : e.symm (0:E)=p := he0 ▸ e.left_inv hp
  have hExt : (extChartAt IE p).symm=(c.symm:E→M) := by
    rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
  have hct : (extChartAt IE p).target=c.target := native_hofer_real_chart_target_eq p
  have hEInv : (e.symm:E→M)=(c.symm:E→M)∘s := rfl
  have hcInv : ContMDiffOn IE IE ∞ c.symm c.target := by
    simpa only [hExt,hct] using (contMDiffOn_extChartAt_symm (I:=IE) (n:=∞) p)
  have hsSm : ContDiff ℝ ∞ s := contDiff_id.add contDiff_const
  have hEInvSm : ContMDiffOn IE IE ∞ e.symm e.target := by
    rw [hEInv]
    exact hcInv.comp hsSm.contMDiff.contMDiffOn (fun _ hx=>hx.2)
  have hSm : ContDiffOn ℝ ∞ f e.target := (hProj.comp_contMDiffOn hEInvSm).contDiffOn
  have hDS : fderiv ℝ s (0:E)=ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id (0:E)).add_const a).fderiv
  have hSa : s (0:E)=a := zero_add _
  have hDC : mfderiv IE IE c.symm a=ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
    have hR : range (IE : E→E)=univ := by rw [modelWithCornersSelf_coe,range_id]
    rw [hR,mfderivWithin_univ,hExt] at h
    exact h
  have hCAt : MDifferentiableAt IE IE c.symm (s 0) := by
    rw [hSa]
    exact ((hcInv a ha).contMDiffAt (c.open_target.mem_nhds ha)).mdifferentiableAt (by simp)
  have hDE : mfderiv IE IE e.symm (0:E)=ContinuousLinearMap.id ℝ E := by
    rw [hEInv,mfderiv_comp (0:E) hCAt ((hsSm.differentiable (by simp) 0).mdifferentiableAt),
      hSa,hDC,mfderiv_eq_fderiv,hDS]
    exact ContinuousLinearMap.ext (fun _=>rfl)
  have hEAt : MDifferentiableAt IE IE e.symm (0:E) :=
    ((hEInvSm 0 h0).contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  have hJAt : MDifferentiableAt IE IV j (e.symm (0:E)) := hj.mdifferentiableAt (by simp)
  have hjf : fderiv ℝ (j∘e.symm) (0:E)=mfderiv IE IV j p := by
    rw [← mfderiv_eq_fderiv,mfderiv_comp (0:E) hJAt hEAt,hES0,hDE]
    exact ContinuousLinearMap.ext (fun _=>rfl)
  have hJF : HasFDerivAt (j∘e.symm) (mfderiv IE IV j p) (0:E) :=
    hjf ▸ (hJAt.comp (0:E) hEAt).differentiableAt.hasFDerivAt
  have hDF : fderiv ℝ f (0:E)=ContinuousLinearMap.id ℝ E :=
    (((L.hasFDerivAt.comp (0:E) hJF).sub_const (L (j p))).fderiv).trans hL
  have hf0 : f (0:E)=0 := by simp [f,nativeBishopProjectedObservation,hES0]
  have hC : ContinuousAt (fderiv ℝ f) (0:E) :=
    ((hSm.continuousOn_fderiv_of_isOpen e.open_target (by simp)) 0 h0).continuousAt
      (e.open_target.mem_nhds h0)
  obtain ⟨δ,hδ,hδB⟩ := Metric.isOpen_iff.mp e.open_target 0 h0
  obtain ⟨ε,hε,hεD⟩ := Metric.continuousAt_iff.mp hC (1/2) (by norm_num)
  let d := min δ ε
  have hd : 0<d := lt_min hδ hε
  have hdB : ball (0:E) d⊆e.target :=
    (ball_subset_ball (min_le_left _ _)).trans hδB
  have hdD (x : E) (hx : x∈ball (0:E) d) :
      ‖fderiv ℝ f x-ContinuousLinearMap.id ℝ E‖≤1/2 := by
    have h := hεD (ball_subset_ball (min_le_right δ ε) hx)
    rw [hDF,dist_eq_norm] at h
    exact h.le
  let B := native_hofer_controlled_nonlinear_ball_chart rfl f (ContinuousLinearEquiv.refl ℝ E)
    (r:=d) (b:=1) hd (by norm_num) (fun x=>by simp)
    (by simp)
    (fun x hx=>(hSm x (hdB hx)).contDiffAt (e.open_target.mem_nhds (hdB hx)))
    (fun x hx=>hdD x hx)
  let Q := e.trans B.chart
  have hSource : B.chart.source⊆e.target := B.source_eq.symm ▸ hdB
  have hTarget : Q.target=B.chart.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr (fun _ h=>hSource (B.chart.map_target h))
  have hQp : p∈Q.source := ⟨hp,B.source_eq.symm ▸ he0.symm ▸ mem_ball_self hd⟩
  have hQ (q : M) (hq : q∈Q.source) : Q q=nativeBishopProjectedObservation j p L q := by
    change B.chart (e q)=_
    rw [B.map_eq]
    exact congrArg (nativeBishopProjectedObservation j p L) (e.left_inv hq.1)
  refine ⟨L,Q,(1/2)*(d/2),by positivity,hL,hQp,?_,hQ,?_,?_,?_⟩
  · simpa only [nativeBishopProjectedObservation,sub_self] using hQ p hQp
  · exact hProj.contMDiffOn.congr hQ
  · change ContMDiffOn IE IE ∞ ((e.symm:E→M)∘(B.chart.symm:E→E)) Q.target
    exact hEInvSm.comp (B.smooth_inverse.contMDiffOn.mono inter_subset_left) inter_subset_right
  · rw [hTarget]
    exact hf0 ▸ B.definite_target

#print axioms native_bishop_observed_tangent_bounded_left_inverse
#print axioms actual_native_bishop_projected_Whitney_target_chart
end CannasHarness.Smooth.Ch11HoferNativeBubble

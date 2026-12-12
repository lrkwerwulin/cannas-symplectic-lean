import CannasHarness.Chapter07ActualCompactCutoff
import CannasHarness.Chapter06NativePullbackCalculus

/-! An ACTUAL globally smooth native curve through any original point
with any original tangent. A real compact cutoff keeps its chart image
inside the true chart target; no curve/flow/exponential witness is input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeGlobalTangentCurve
open CannasHarness.Smooth.Ch07ActualCompactCutoff
open CannasHarness.Smooth.Ch06PullbackCalculus
variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Construct an actual global native C-infinity curve with EXACT
original time-zero tangent. The compact cutoff is only a chart device,
not an assumed one-parameter subgroup or group exponential. -/
theorem exists_native_global_tangent_curve (p : M) (a : D) :
    ∃ gamma : ℝ→M,ContMDiff IR ID ∞ gamma ∧ gamma 0=p ∧
      mfderiv IR ID gamma 0 (1 : ℝ)=a := by
  let c := chartAt D p
  have hp : p∈c.source := mem_chart_source D p
  let l : ℝ→D := fun t ↦ c p+t•a
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : l 0∈c.target := by simpa only [l,zero_smul,add_zero] using c.map_source hp
  have hU : IsOpen (l⁻¹' c.target) := c.open_target.preimage hl.continuous
  obtain ⟨eps,heps,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hKO : ({0} : Set ℝ)⊆Metric.ball 0 eps := by
    intro x hx
    have hx0 : x=0 := mem_singleton_iff.mp hx
    subst x
    simpa only [Metric.mem_ball,dist_self] using heps
  obtain ⟨rho,L,B,hrho,_,hsupp,hLO,hB,h0B,_,hOne,hRange⟩ :=
    exists_native_compact_cutoff (E := ℝ) ({0} : Set ℝ) (Metric.ball 0 eps)
      isCompact_singleton Metric.isOpen_ball hKO
  let s : ℝ→ℝ := fun t ↦ rho t*t
  have hs : ContDiff ℝ ∞ s := hrho.contDiff.mul contDiff_id
  have hImage (t : ℝ) : l (s t)∈c.target := by
    by_cases hrt : rho t=0
    · simpa only [s,hrt,zero_mul] using h0
    · have htL : t∈L := hsupp (subset_closure (show t∈Function.support rho from hrt))
      have htball := hLO htL
      have ht : |t|<eps := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using htball
      have hab : |s t|≤|t| := by
        change |rho t*t|≤|t|
        rw [abs_mul,abs_of_nonneg (hRange t).1]
        nlinarith [(hRange t).2,abs_nonneg t]
      exact hBall (show s t∈Metric.ball 0 eps from by
        simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using lt_of_le_of_lt hab ht)
  let gamma : ℝ→M := fun t ↦ c.symm (l (s t))
  have hg : ContMDiff IR ID ∞ gamma :=
    (show ContMDiffOn ID ID ∞ c.symm c.target from contMDiffOn_chart_symm).comp_contMDiff
      ((hl.comp hs).contMDiff) hImage
  have hg0 : gamma 0=p := by
    change c.symm (c p+(rho 0*0)•a)=p
    rw [mul_zero,zero_smul,add_zero,c.left_inv hp]
  have hNear : gamma =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ c.symm (l t)) := by
    filter_upwards [hB.mem_nhds (h0B (mem_singleton 0))] with t ht
    change c.symm (l (rho t*t))=c.symm (l t)
    rw [hOne t ht,one_mul]
  let A : ℝ→L[ℝ]D := (1 : ℝ→L[ℝ]ℝ).smulRight a
  have hlJet : (mfderiv IR ID l 0 : ℝ→L[ℝ]D)=A := by
    rw [mfderiv_eq_fderiv]
    have h : HasFDerivAt l A 0 := by
      have h0 := (A.hasFDerivAt.const_add (c p) : HasFDerivAt (fun t : ℝ ↦ c p+A t) A 0)
      change HasFDerivAt l A 0 at h0
      exact h0
    exact h.fderiv
  have hci : MDifferentiableAt ID ID c.symm (c p) :=
    ((contMDiffOn_chart_symm (I := ID) (n := ∞) (c p) (c.map_source hp)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp)
  have hJet := mfderiv_comp (0 : ℝ) (show MDifferentiableAt ID ID c.symm (l 0) from by
    simpa only [l,zero_smul,add_zero] using hci) (hl.contMDiff.mdifferentiableAt (x := 0) (by simp))
  have hInv : (mfderiv ID ID c.symm (c p) : D→L[ℝ]D)=ContinuousLinearMap.id ℝ D := chart_inverse_base p
  change (mfderiv IR ID (fun t : ℝ ↦ c.symm (l t)) 0 : ℝ→L[ℝ]D)=
    (mfderiv ID ID c.symm (l 0)).comp (mfderiv IR ID l 0) at hJet
  rw [show l 0=c p by simp only [l,zero_smul,add_zero],hInv] at hJet
  have hv := congrArg (fun L : ℝ→L[ℝ]D ↦ L (1 : ℝ)) hJet
  change mfderiv IR ID (fun t : ℝ ↦ c.symm (l t)) 0 (1 : ℝ)=mfderiv IR ID l 0 (1 : ℝ) at hv
  have hNearVal := congrArg (fun L : ℝ→L[ℝ]D ↦ L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := IR) (I' := ID) hNear)
  have hLineVal := congrArg (fun L : ℝ→L[ℝ]D ↦ L (1 : ℝ)) hlJet
  refine ⟨gamma,hg,hg0,?_⟩
  exact hNearVal.trans (hv.trans (hLineVal.trans (by change (1 : ℝ)•a=a; exact one_smul ℝ a)))

end CannasHarness.Chapter28NativeGlobalTangentCurve

import CannasHarness.HW23ActualMixedTimeExteriorDerivative

/-! A genuine local model of the actual circle-time action, with its
horizontal and time derivatives at time zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

def actualCircleTimeChart (x : M) (q : ℝ × E) : E :=
  extChartAt IM x (circleTime M (q.1,(extChartAt IM x).symm q.2))

omit [IsManifold IM ∞ M] in
theorem actualCircleTimeChart_zero (x : M) {u : E} (hu : u ∈ (extChartAt IM x).target) :
    actualCircleTimeChart M x (0,u) = u := by
  unfold actualCircleTimeChart circleTime
  rw [Circle.exp_zero,one_smul,(extChartAt IM x).right_inv hu]

omit [IsManifold IM ∞ M] in
theorem circleTimeOrbit_contMDiff
    (h : ContMDiff IP IM ∞ (circleTime M)) (p : M) :
    ContMDiff IR IM ∞ (fun t : ℝ => Circle.exp t • p) :=
  h.comp (contMDiff_id.prodMk contMDiff_const)

theorem actualCircleTimeChart_contDiffAt
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) (t : ℝ) {u : E}
    (hu : u ∈ (extChartAt IM x).target)
    (ht : circleTime M (t,(extChartAt IM x).symm u) ∈ (extChartAt IM x).source) :
    ContDiffAt ℝ 2 (actualCircleTimeChart M x) (t,u) := by
  let a := extChartAt IM x
  let c := fun q : ℝ × E => (q.1,a.symm q.2)
  have ha : ContMDiffAt IM IM 2 a.symm u :=
    (contMDiffOn_extChartAt_symm (I := IM) (n := 2) x).contMDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hu)
  have hb : ContMDiffAt IP IP 2 c (t,u) :=
    contMDiffAt_fst.prodMk ((ha.comp (t,u) contMDiffAt_snd))
  have hm : ContMDiffAt IP IM 2 (circleTime M ∘ c) (t,u) :=
    (((contMDiff_infty.mp h) 2) (t,a.symm u)).comp (t,u) hb
  have hx : circleTime M (t,a.symm u) ∈ (chartAt E x).source := by
    simpa [a,extChartAt_source] using ht
  have ha' : ContMDiffAt IM IM 2 a (circleTime M (t,a.symm u)) :=
    contMDiffAt_extChartAt' (I := IM) hx
  have hg : ContMDiffAt IP IM 2 (actualCircleTimeChart M x) (t,u) :=
    ha'.comp (t,u) hm
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hg
  exact hg.contDiffAt

theorem actualCircleTimeChart_horizontalAtZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) {u : E}
    (hu : u ∈ (extChartAt IM x).target) (v : E) :
    fderiv ℝ (actualCircleTimeChart M x) (0,u) (flowHorizontal v) = v := by
  have ht : circleTime M (0,(extChartAt IM x).symm u) ∈ (extChartAt IM x).source := by
    simpa [circleTime] using (extChartAt IM x).map_target hu
  have hd := (actualCircleTimeChart_contDiffAt M h x 0 hu ht).differentiableAt (by simp)
  have he : (fun q => actualCircleTimeChart M x (0,q)) =ᶠ[𝓝 u] (fun q : E => q) := by
    filter_upwards [(standardExtChartTarget_open M x).mem_nhds hu] with q hq
    exact actualCircleTimeChart_zero M x hq
  rw [fderiv_restrict_flowHorizontal (actualCircleTimeChart M x) 0 u v hd,he.fderiv_eq]
  exact (congrArg (fun L : E →L[ℝ] E => L v) (hasFDerivAt_id (𝕜 := ℝ) u).fderiv)

theorem actualCircleTimeChart_timeAtZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) {u : E}
    (hu : u ∈ (extChartAt IM x).target) :
    fderiv ℝ (actualCircleTimeChart M x) (0,u) (flowTimeVector E) =
      mfderiv IM IM (extChartAt IM x) ((extChartAt IM x).symm u)
        (circleOrbitField IM M ((extChartAt IM x).symm u)) := by
  let a := extChartAt IM x
  let p := a.symm u
  let f : ℝ → M := fun t => Circle.exp t • p
  have h0 : f 0 = p := by simp [f]
  have hp : p ∈ a.source := a.map_target hu
  have ht : circleTime M (0,a.symm u) ∈ a.source := by simpa [circleTime] using hp
  have hG := (actualCircleTimeChart_contDiffAt M h x 0 hu ht).differentiableAt (by simp)
  have hF : MDifferentiableAt IR IM f 0 :=
    ((circleTimeOrbit_contMDiff M h p) 0).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt IM IM a (f 0) := by
    rw [h0]
    apply mdifferentiableAt_extChartAt
    simpa [a,extChartAt_source] using hp
  have eq := mfderiv_comp_apply (x := (0:ℝ)) (f := f) (g := a) hA hF
    (show TangentSpace IR (0:ℝ) from (1:ℝ))
  rw [mfderiv_eq_fderiv,h0] at eq
  rw [fderiv_restrict_flowTime (actualCircleTimeChart M x) 0 u hG]
  exact eq

#print axioms actualCircleTimeChart_zero
#print axioms circleTimeOrbit_contMDiff
#print axioms actualCircleTimeChart_contDiffAt
#print axioms actualCircleTimeChart_horizontalAtZero
#print axioms actualCircleTimeChart_timeAtZero

end CannasHarness.HW23

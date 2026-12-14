import CannasHarness.Chapter23ActualCircleBundleCocycle
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Cannas §23.2, printed p.145 b001: the full transition for
the actual circle action coordinates on the actual overlap.
Use the original AddCircle interval charts and real subtraction
in those windows, not an assumed smooth circle group structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
noncomputable section
open Filter Set Function IsManifold
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleProductTransition
open Ch23CircleLocalTimeLift Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
  Ch23CircleBundleCocycle Smooth.Chapter23NativeAddCircleAtlas

local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IE" => (𝓘(ℝ,Eta))

private theorem center_in_native_interval {P : ℝ} (hP : 0 < P) (a : ℝ) :
    a ∈ (actualCircleWindow P hP (a-P/2)).source := by
  change a ∈ Ioo (a-P/2) (a-P/2+P)
  exact ⟨by linarith,by linarith⟩

private theorem native_mod_projection_germ {P : ℝ} (hP : 0 < P) (a : ℝ) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffAt IR IR ∞ (fun r : ℝ ↦ (r : AddCircle P)) a := by
  letI := actualAddCircleChartedSpace P hP
  letI := actualAddCircle_isManifold P hP
  let e := actualCircleWindow P hP (a-P/2)
  have he : e.symm ∈ maximalAtlas IR ∞ (AddCircle P) :=
    subset_maximalAtlas (actualAddCircleWindow_mem_atlas P hP (a-P/2))
  have hm : ContMDiffAt IR IR ∞ (e.symm.symm : ℝ → AddCircle P) a :=
    contMDiffAt_symm_of_mem_maximalAtlas he (center_in_native_interval hP a)
  rw [OpenPartialHomeomorph.symm_symm] at hm
  have heq : (e : ℝ → AddCircle P) = fun r : ℝ ↦ (r : AddCircle P) :=
    funext (actualCircleWindow_apply P hP (a-P/2))
  rw [heq] at hm
  exact hm

/-- An actual inverse interval chart lifts the class on an honest
neighborhood of the specified circle point, smoothly at that point. -/
private theorem native_mod_point_local_rep {P : ℝ} (hP : 0 < P) (x : AddCircle P) :
    letI := actualAddCircleChartedSpace P hP
    ∃ r : AddCircle P → ℝ, ContMDiffAt IR IR ∞ r x ∧
      (fun z ↦ (r z : AddCircle P)) =ᶠ[𝓝 x] id := by
  letI := actualAddCircleChartedSpace P hP
  letI := actualAddCircle_isManifold P hP
  let a : ℝ := Quotient.out x
  let e := actualCircleWindow P hP (a-P/2)
  have heA : e a = x :=
    (actualCircleWindow_apply P hP (a-P/2) a).trans (QuotientAddGroup.out_eq' x)
  have hx : x ∈ e.target := heA ▸ e.map_source (center_in_native_interval hP a)
  have he : e.symm ∈ maximalAtlas IR ∞ (AddCircle P) :=
    subset_maximalAtlas (actualAddCircleWindow_mem_atlas P hP (a-P/2))
  refine ⟨e.symm,contMDiffAt_of_mem_maximalAtlas he hx,?_⟩
  filter_upwards [e.open_target.mem_nhds hx] with z hz
  exact (actualCircleWindow_apply P hP (a-P/2) (e.symm z)).symm.trans (e.right_inv hz)

/-- Actual subtraction on the same circle is native smooth at
every pair: use two inverse interval charts, real affine subtraction,
and the actual quotient projection. No Lie-group structure is assumed. -/
theorem native_circle_subtraction_germ {P : ℝ} (hP : 0 < P) (z : AddCircle P × AddCircle P) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffAt (ModelWithCorners.prod IR IR) IR ∞ (fun w : AddCircle P × AddCircle P ↦ w.1 - w.2) z := by
  letI := actualAddCircleChartedSpace P hP
  obtain ⟨r,hr,hre⟩ := native_mod_point_local_rep hP z.1
  obtain ⟨s,hs,hse⟩ := native_mod_point_local_rep hP z.2
  have hR : ContMDiffAt (ModelWithCorners.prod IR IR) IR ∞ (r ∘ Prod.fst) z :=
    hr.comp z contMDiffAt_fst
  have hS : ContMDiffAt (ModelWithCorners.prod IR IR) IR ∞ (s ∘ Prod.snd) z :=
    hs.comp z contMDiffAt_snd
  have hSub : ContDiff ℝ ∞ (fun u : ℝ × ℝ ↦ u.1 - u.2) := contDiff_fst.sub contDiff_snd
  have hDiff : ContMDiffAt (ModelWithCorners.prod IR IR) IR ∞ (fun u ↦ r u.1 - s u.2) z :=
    hSub.contDiffAt.contMDiffAt.comp z (hR.prodMk_space hS)
  have hMod : ContMDiffAt (ModelWithCorners.prod IR IR) IR ∞
      (fun u ↦ ((r u.1 - s u.2 : ℝ) : AddCircle P)) z :=
    (native_mod_projection_germ hP (r z.1 - s z.2)).comp z hDiff
  have hEq : (fun u : AddCircle P × AddCircle P ↦ u.1 - u.2) =ᶠ[𝓝 z]
      (fun u ↦ ((r u.1 - s u.2 : ℝ) : AddCircle P)) := by
    filter_upwards [hre.comp_tendsto (continuousAt_fst : ContinuousAt Prod.fst z),
      hse.comp_tendsto (continuousAt_snd : ContinuousAt Prod.snd z)] with u hu hv
    change ((r u.1 : ℝ) : AddCircle P) = u.1 at hu
    change ((s u.2 : ℝ) : AddCircle P) = u.2 at hv
    rw [AddCircle.coe_sub,hu,hv]
  exact hMod.congr_of_eventuallyEq hEq

variable {P : ℝ} {μ : Amb → ℝ} [MulAction (RealCircle P) (ZeroFiber μ)]

/-- The original change of bundle coordinates on the literal chart
overlap, in additive notation on the actual circle. -/
def actualBundleSwitch (A B : RestrictedSection P μ) (z : AddCircle P × Eta) : AddCircle P × Eta :=
  (z.1 - phase A B z.2, change A B z.2)

/-- The full change, jointly in the circle and base variables, is
smooth at the indicated point of the actual overlap. On a genuine
neighborhood it preserves the original representative given by the
action. The smooth germs are the native phase and true base change;
this does not assume a pre-existing smooth bundle atlas. -/
theorem actual_bundle_switch_joint_smooth (A B : RestrictedSection P μ)
    (hP : 0 < P) (h : AddCircle P) (y : Eta) (hy : y ∈ overlap A B)
    (hT : ContDiffAt ℝ ∞ (change A B) y)
    (hPhase : letI := actualAddCircleChartedSpace P hP
      ContMDiffAt IE IR ∞ (phase A B) y) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffAt (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IE) ∞ (actualBundleSwitch A B) (h,y) ∧
      ∀ᶠ z : AddCircle P × Eta in 𝓝 (h,y), z.2 ∈ overlap A B ∧
        (Multiplicative.ofAdd (actualBundleSwitch A B z).1 : RealCircle P) •
          B.representative (actualBundleSwitch A B z).2 =
          (Multiplicative.ofAdd z.1 : RealCircle P) • A.representative z.2 := by
  letI := actualAddCircleChartedSpace P hP
  have hF : ContMDiffAt (ModelWithCorners.prod IR IE) IR ∞ (Prod.fst : AddCircle P × Eta → AddCircle P) (h,y) :=
    contMDiffAt_fst
  have hS : ContMDiffAt (ModelWithCorners.prod IR IE) IE ∞ (Prod.snd : AddCircle P × Eta → Eta) (h,y) :=
    contMDiffAt_snd
  have hp : ContMDiffAt (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IR) ∞
      (fun z : AddCircle P × Eta ↦ (z.1, phase A B z.2)) (h,y) :=
    hF.prodMk (hPhase.comp (h,y) hS)
  have hFiber : ContMDiffAt (ModelWithCorners.prod IR IE) IR ∞
      (fun z : AddCircle P × Eta ↦ z.1 - phase A B z.2) (h,y) :=
    (native_circle_subtraction_germ hP (h,phase A B y)).comp (h,y) hp
  have hBase : ContMDiffAt (ModelWithCorners.prod IR IE) IE ∞
      (fun z : AddCircle P × Eta ↦ change A B z.2) (h,y) :=
    hT.contMDiffAt.comp (h,y) hS
  refine ⟨hFiber.prodMk hBase,?_⟩
  have hNear : ∀ᶠ z : AddCircle P × Eta in 𝓝 (h,y), z.2 ∈ overlap A B :=
    (show ContinuousAt (Prod.snd : AddCircle P × Eta → Eta) (h,y) from
      continuousAt_snd).preimage_mem_nhds ((overlap_open A B).mem_nhds hy)
  filter_upwards [hNear] with z hz
  exact ⟨hz,actual_bundle_switch_fiber_coordinate A B hz z.1⟩

#print axioms native_circle_subtraction_germ
#print axioms actual_bundle_switch_joint_smooth
end CannasHarness.Ch23CircleBundleProductTransition

import CannasHarness.Chapter06RiemannianBasedNearestVariation
import CannasHarness.Chapter06RiemannianCompactExpOwnBranch
import CannasHarness.Chapter06RiemannianNativePhaseFrame

/-! Every ambient pair in a full open neighborhood of a point on the
compact diagonal has a small actual minimizing geodesic, using the
fixed chart and the same glued ambient exponential. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))

theorem CompactNativeExponential.short_pair_neighborhood
    {G : SmoothRiemannianMetric E M} {K : Set M} (g : CompactNativeExponential G K)
    {p : M} (hp : p ∈ K) :
    ∃ (O : Set (M × M)) (A : ActualChartSprayGerm G p), IsOpen O ∧ (p,p) ∈ O ∧
      ∀ x y : M, (x,y) ∈ O → ∃ (_ : x ∈ (extChartAt IE p).source)
        (B : ActualBasedNormalBall G p A (extChartAt IE p x)) (v : E),
        v ∈ Metric.ball (0:E) B.radius ∧
        anchorRadialNorm G p (extChartAt IE p x) v < B.barrier ∧
        B.point v = y ∧
        let z : TM := ⟨x,chartFrame p v x⟩
        z ∈ g.domain ∧ g.toFun z = y := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  let c := extChartAt IE p
  let C := nativePhaseChart (E := E) p
  let a : E × E := (c p,c p)
  let b : E × E := (c p,0)
  obtain ⟨e,he,W,r,δ,hWo,hWp,hr,hδ,ha,hb,hBalls⟩ := exists_uniform_actual_based_normal_pairs G p A
  have hpS : p ∈ c.source := mem_extChartAt_source p
  have hpT : c p ∈ c.target := c.map_source hpS
  have hbT : b ∈ C.target := by
    change (extChartAt IE p p,(0:E)) ∈ C.target
    rw [← nativePhaseChart_zero p p hpS]
    exact C.map_source ((nativePhaseChart_source p (tangentZero p)).2 hpS)
  have hbZ : C.symm b = tangentZero p := by
    rw [nativePhaseChart_symm_chartFrame p p hpS]
    change (⟨p,chartFrame p 0 p⟩ : TM) = ⟨p,0⟩
    unfold chartFrame
    rw [map_zero]
  let Z : E × E → TM := C.symm ∘ e.symm
  have hInvC : ContinuousAt e.symm a := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ha)
  have hZC : ContinuousAt Z a :=
    (continuousAt_extChartAt_symm'' (I := IT) hbT).comp_of_eq hInvC hb
  have hZ0 : Z a = tangentZero p := by
    change C.symm (e.symm a) = _
    rw [hb,hbZ]
  have hZT : Tendsto Z (𝓝 a) (𝓝 (tangentZero p : TM)) := hZ0 ▸ hZC
  have hEq : ∀ᶠ w in 𝓝 a, g.toFun (Z w) = nativeExpPatch A (Z w) :=
    hZT.eventually (g.agrees_with_centered_branch hp A)
  have hDom : ∀ᶠ w in 𝓝 a, Z w ∈ g.domain :=
    hZT.eventually (g.domain_open.mem_nhds (g.includes_zero hp))
  have hW : ∀ᶠ w in 𝓝 a, w.1 ∈ W :=
    continuous_fst.continuousAt.preimage_mem_nhds (hWo.mem_nhds hWp)
  have hV : ∀ᶠ w in 𝓝 a, (e.symm w).2 ∈ Metric.ball (0:E) r := by
    have hV0 : (e.symm a).2 = 0 := congrArg (fun v : E × E => v.2) hb
    have h := Metric.isOpen_ball.mem_nhds (show (e.symm a).2 ∈ Metric.ball (0:E) r from
      hV0.symm ▸ Metric.mem_ball_self hr)
    exact hInvC.snd.preimage_mem_nhds h
  let N : E × E → ℝ := fun w => anchorRadialNorm G p w.1 (e.symm w).2
  have hN : ContinuousAt N a := by
    have hg : ContinuousAt (chartGram G p) (c p) := (chartGram_smooth G p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hpT)
    have hFirst : ContinuousAt (Prod.fst : E × E → E) a := continuous_fst.continuousAt
    have hG : ContinuousAt (fun w : E × E => chartGram G p w.1) a :=
      hg.comp_of_eq hFirst (show a.1 = c p from rfl)
    exact Real.continuous_sqrt.continuousAt.comp ((hG.clm_apply hInvC.snd).clm_apply hInvC.snd)
  have hN0 : N a = 0 := by
    change anchorRadialNorm G p (c p) (e.symm a).2 = 0
    rw [hb,anchorRadialNorm_zero]
  have hδN : ∀ᶠ w in 𝓝 a, N w < δ := hN.preimage_mem_nhds
    (isOpen_Iio.mem_nhds (show N a < δ from hN0.symm ▸ hδ))
  have hEa : ∀ᶠ w in 𝓝 a, w ∈ e.target := e.open_target.mem_nhds ha
  let P : Set (E × E) := {w | w ∈ e.target ∧ w.1 ∈ W ∧
        (e.symm w).2 ∈ Metric.ball (0:E) r ∧ N w < δ ∧
        Z w ∈ g.domain ∧ g.toFun (Z w) = nativeExpPatch A (Z w)}
  have hP : P ∈ 𝓝 a := hEa.and (hW.and (hV.and (hδN.and (hDom.and hEq))))
  obtain ⟨U,hU,hUo,hUa⟩ := mem_nhds_iff.mp hP
  let J : M × M → E × E := fun w => (c w.1,c w.2)
  let D := c.source ×ˢ c.source
  let O := D ∩ J ⁻¹' U
  have hC0 := continuousOn_extChartAt (I := IE) p
  have hJ : ContinuousOn J D :=
    (hC0.comp continuousOn_fst (fun _ hw => hw.1)).prodMk
      (hC0.comp continuousOn_snd (fun _ hw => hw.2))
  have hO := hJ.isOpen_inter_preimage
    ((isOpen_extChartAt_source (I := IE) p).prod (isOpen_extChartAt_source (I := IE) p)) hUo
  refine ⟨O,A,hO,⟨⟨hpS,hpS⟩,hUa⟩,?_⟩
  intro x y hxy
  let w := J (x,y)
  let z := e.symm w
  let v := z.2
  have h := hU (show w ∈ U from hxy.2)
  have hpW : c x ∈ W := h.2.1
  obtain ⟨B,hBr,hBδ,hBe⟩ := hBalls (c x) hpW
  have hE : e z = (c x,c y) := e.right_inv h.1
  rw [he] at hE
  have he1 : z.1 = c x := congrArg Prod.fst hE
  have he2 : A.exp (c x,v) = c y := by
    have hs : (c x,v) = z := Prod.ext he1.symm rfl
    rw [hs]
    exact congrArg Prod.snd hE
  have hVball : v ∈ Metric.ball (0:E) B.radius := hBr.symm ▸ h.2.2.1
  have hSmall : anchorRadialNorm G p (c x) v < B.barrier := hBδ.symm ▸ h.2.2.2.1
  have hPt : B.point v = y := by
    change c.symm (B.e v) = y
    rw [B.apply_eq]
    change c.symm (A.exp (c x,v)) = y
    rw [he2,c.left_inv hxy.1.2]
  let t : TM := ⟨x,chartFrame p v x⟩
  have hZt : Z w = t := by
    change C.symm z = t
    rw [show z = (c x,v) from Prod.ext he1 rfl,nativePhaseChart_symm_chartFrame p x hxy.1.1 v]
  have hNt : nativeExpPatch A t = y := by
    change c.symm (A.exp (C t)) = y
    rw [nativePhaseChart_apply_chartFrame p x hxy.1.1 v,he2,c.left_inv hxy.1.2]
  have hDo : t ∈ g.domain := by
    rw [← hZt]
    exact h.2.2.2.2.1
  have hEqt : g.toFun t = nativeExpPatch A t := by
    rw [← hZt]
    exact h.2.2.2.2.2
  exact ⟨hxy.1.1,B,v,hVball,hSmall,hPt,hDo,hEqt.trans hNt⟩

#print axioms CompactNativeExponential.short_pair_neighborhood
end CannasHarness.Smooth.Ch06RiemannianCoordinates

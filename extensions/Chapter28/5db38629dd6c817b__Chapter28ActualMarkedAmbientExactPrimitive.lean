import CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedAmbientExactPrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualTransverseGermExtension
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart

section LocalSmooth
variable {Y E M:Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The native coefficients are smooth in every actual ambient
chart, exactly on the portion mapping back to the open domain. -/
theorem actualPullbackSmooth_inChart_onOpen {k:ℕ} (B:Form Y Y k) (hB:B.IsSmooth)
    (f:M→Y) (O:Set M) (hO:IsOpen O) (hf:ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f O) (p:M) :
    ContDiffOn ℝ ∞ (Form.inChart (Form.pullback (E:=E) f B) p)
      ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O) := by
  let c := chartAt E p
  let S := c.target ∩ c.symm ⁻¹' O
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hS : IsOpen S := hc.continuousOn.isOpen_inter_preimage c.open_target hO
  let g := f ∘ c.symm
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ g S :=
    hf.comp (hc.mono inter_subset_left) (fun _ hz↦hz.2)
  have hs : ContDiffOn ℝ ∞ (fun z:E↦(show E [⋀^Fin k]→L[ℝ]ℝ from Form.pullback (E:=E) g B z)) S := by
    intro z hz
    exact (actual_local_pullback_contDiffAt B hB g hS hg z hz).contDiffWithinAt
  refine hs.congr ?_
  intro z hz
  let D : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (c.symm:E→M) z
  let F : E→L[ℝ]Y := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f (c.symm z)
  have hj : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) g z:E→L[ℝ]Y)=F.comp D :=
    mfderiv_comp z (((hf (c.symm z) hz.2).contMDiffAt (hO.mem_nhds hz.2)).mdifferentiableAt (by simp))
      (((hc z hz.1).contMDiffAt (c.open_target.mem_nhds hz.1)).mdifferentiableAt (by simp))
  apply ContinuousAlternatingMap.ext
  intro v
  change B (f (c.symm z)) (fun i↦F (D (v i)))=B (f (c.symm z)) (fun i↦(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) g z) (v i))
  rw [hj]
  rfl
end LocalSmooth

variable {L D Y E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "X" => (L×Y)
local notation "V" => (D×Y)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local instance exactAmbientMixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- Transfer the literal primitive through the actual inverse
mixed chart. The resulting native one-form is exact for the
full physical comparison tensor, not merely along sections. -/
theorem exists_actualMarkedAmbientExactPrimitive
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (T:Form E M 2) (b:Y→A₁) (r:ℝ) (hr:0<r)
    (hb:ContDiffOn ℝ ∞ b (Metric.ball 0 r)) (h0:b 0=0)
    (hSrc:∀t:L,∀y∈Metric.ball 0 r,(t,y)∈e.source)
    (hModel:∀t:L,∀y∈Metric.ball 0 r,∀u v:V,
      Form.eval₂ (Form.pullback (E:=V) (e:X→M) T) (t,y) u v=extDeriv b y ![u.2,v.2]) :
    ∃s>0, s<r ∧
      let q := actualMarkedChartTransverseReadout e
      let O := e.target ∩ q ⁻¹' Metric.ball (0:Y) s
      IsOpen O ∧
      ∃a:Form E M 1,
        (∀t:L,e (t,0)∈O ∧ a (e (t,0))=0) ∧
        (∀p∈O,a p=Form.pullback (E:=E) q (show Form Y Y 1 from b) p) ∧
        (∀p:M, ContDiffOn ℝ ∞ (Form.inChart a p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O)) ∧
        ∀p∈O, Form.exteriorDerivative a p=T p := by
  obtain ⟨s,hs,hsr,B,hB,_,hBg⟩ := exists_actualSmoothExtensionOnSmallerBall b 0 r hr hb
  let q := actualMarkedChartTransverseReadout e
  let O := e.target ∩ q ⁻¹' Metric.ball (0:Y) s
  have hq := actualMarkedChartTransverseReadout_smooth e
  have hO : IsOpen O := hq.continuousOn.isOpen_inter_preimage e.open_target Metric.isOpen_ball
  have hB' : (show Form Y Y 1 from B).IsSmooth := by
    intro p
    rw [inChart_model]
    exact hB.contDiffOn
  let a : Form E M 1 := Form.pullback (E:=E) q (show Form Y Y 1 from B)
  have hEq (p:M) (hp:p∈O) : a p=Form.pullback (E:=E) q (show Form Y Y 1 from b) p := by
    change (B (q p)).compContinuousLinearMap (mfderiv Iₘ Iᵧ q p)=
      (b (q p)).compContinuousLinearMap (mfderiv Iₘ Iᵧ q p)
    rw [hBg hp.2]
  refine ⟨s,hs,hsr,hO,a,?_,hEq,
    actualPullbackSmooth_inChart_onOpen (show Form Y Y 1 from B) hB' q O hO (hq.mono inter_subset_left),?_⟩
  · intro t
    have hT := hSrc t (0:Y) (Metric.mem_ball_self hr)
    have hQr : q (e (t,0))=0 := congrArg Prod.snd (e.left_inv hT)
    have hp : e (t,0)∈O := ⟨e.map_source hT,by show q (e (t,0))∈Metric.ball (0:Y) s; rw [hQr]; exact Metric.mem_ball_self hs⟩
    refine ⟨hp,?_⟩
    rw [hEq _ hp]
    change (b (q (e (t,0)))).compContinuousLinearMap (mfderiv Iₘ Iᵧ q (e (t,0)))=0
    rw [hQr,h0]
    rfl
  intro p hp
  let x := e.symm p
  let y := q p
  let P : E→L[ℝ]V := mfderiv Iₘ Iₓ (e.symm:M→X) p
  let Q : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x
  have hy : y∈Metric.ball (0:Y) s := hp.2
  have hy' : y∈Metric.ball (0:Y) r := Metric.ball_subset_ball hsr.le hy
  have hE : e x=p := e.right_inv hp.1
  have hv (u:E) : Q (P u)=u :=
    congrArg (fun Z:E→L[ℝ]E↦Z u) (actualMarkedChart_native_rightInverse e p hp.1)
  have hD : (mfderiv Iₘ Iᵧ q p:E→L[ℝ]Y)=(ContinuousLinearMap.snd ℝ D Y).comp P :=
    actualMarkedChartTransverseReadout_deriv e p hp.1
  have hN := exteriorDerivative_pullback_onOpen q hO (hq.mono inter_subset_left) (show Form Y Y 1 from B) hB' p hp
  rw [exteriorDerivative_model] at hN
  have hDB : extDeriv B y=extDeriv b y := (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) hBg).extDeriv_eq
  change Form.exteriorDerivative a p=(extDeriv B y).compContinuousLinearMap (mfderiv Iₘ Iᵧ q p) at hN
  rw [hDB,hD] at hN
  rw [hN]
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w=![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  let u := w 0
  let v := w 1
  have heval := hModel x.1 x.2 hy' (P u) (P v)
  have hm := actualLocalPullback_eval₂ T (e:X→M) x (P u) (P v)
  have hdvec : ((ContinuousLinearMap.snd ℝ D Y).comp P ∘ ![u,v])= ![(P u).2,(P v).2] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv b y ((ContinuousLinearMap.snd ℝ D Y).comp P ∘ ![u,v])=Form.eval₂ T p u v
  rw [hdvec]
  exact heval.symm.trans (hm.trans (by change Form.eval₂ T (e x) (Q (P u)) (Q (P v))=_; rw [hE,hv u,hv v]))

end CannasHarness.Chapter28ActualMarkedAmbientExactPrimitive

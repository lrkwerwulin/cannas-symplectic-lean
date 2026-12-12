import CannasHarness.Chapter28ActualCylinderMoserTransport
import CannasHarness.Chapter28ActualMoserCylinderNativeChart
import CannasHarness.Chapter28ActualMovingNativeMoserCoordinates
import CannasHarness.Chapter28ActualNativeFlowFirstIntegral

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeMoserPencilTransport

open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06CylinderCalculus
open CannasHarness.Chapter28ActualMoserCylinderNativeChart
open CannasHarness.Chapter28ActualCylinderMoserTransport
open CannasHarness.Chapter28ActualMovingNativeMoserCoordinates
open CannasHarness.Chapter28ActualNativeFlowFirstIntegral

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod IR IE)
local notation "T" => Icc (0:ℝ) 1
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)


/-- Actual native Moser time derivative along the genuine common
initial domain. The cylinder calculation is attached at the
moving center chart without making the partial charts global.
The proof works also at closed-unit endpoints because the flow
and coefficients are genuinely smooth on an open spacetime germ. -/
theorem actualNativeMoserObserved_hasDerivAt_zero
    (P:ℝ→Form E M 2) (α:Form E M 1)
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F)
    (U V:Set M) (hU:IsOpen U)
    (vel:ℝ→M→E)
    (hW:∀(p:M)(t:ℝ)(x:E),x∈(chartAt E p).target→(chartAt E p).symm x∈V→
      ContDiffAt ℝ ∞ (fun z:ℝ×E↦Form.inChart (P z.1) p z.2) (t,x))
    (hα:∀(p:M)(x:E),x∈(chartAt E p).target→(chartAt E p).symm x∈V→
      ContDiffAt ℝ ∞ (Form.inChart α p) x)
    (hStay:∀a∈U,∀t∈T,F (t,a)∈V ∧
      (mfderiv IR IE (fun s:ℝ↦F (s,a)) t:ℝ→L[ℝ]E) (1:ℝ)=vel t (F (t,a)))
    (hNeg:∀t∈T,∀b∈V,∀v:E,Form.eval₂ (P t) b (vel t b) v= -Form.eval₁ α b v)
    (hTime:∀t∈T,∀b∈V,Form.exteriorDerivative (P t) b=0 ∧
      HasDerivAt (fun s:ℝ↦(show A₂ from P s b)) (Form.exteriorDerivative α b) t)
    (a:M) (ha:a∈U) (t:ℝ) (ht:t∈T) (v:Fin 2→E) :
    HasDerivAt (fun s:ℝ↦Form.pullback (E:=E) (F:=E) (fun p:M↦F (s,p)) (P s) a v) 0 t := by
  let b := F (t,a)
  let r := chartAt E a
  let c := chartAt E b
  let y := r a
  let f := actualMovingNativeFlowCoordinate (E:=E) F a b
  let W : ℝ×E→A₂ := fun s↦Form.inChart (P s.1) b s.2
  let β : E→A₁ := Form.inChart α b
  have hR : a∈r.source := mem_chart_source E a
  have hy : y∈r.target := r.map_source hR
  have hb : b∈c.source := mem_chart_source E b
  have hc : c b∈c.target := c.map_source hb
  have hr : r.symm y=a := r.left_inv hR
  have hC : c.symm (c b)=b := c.left_inv hb
  have hfb : f (t,y)=c b := by
    change c (F (t,r.symm y))=c b
    rw [hr]
  have hBv : b∈V := (hStay a ha t ht).1
  have hVB : c.symm (c b)∈V := hC.symm ▸ hBv
  have hF0 : ContDiffAt ℝ ∞ f (t,y) :=
    actualMovingNativeFlowCoordinate_contDiffAt F hF a b t y hy (hr.symm ▸ hb)
  have hW0 : DifferentiableAt ℝ W (t,f (t,y)) := by
    rw [hfb]
    exact (hW b t (c b) hc hVB).differentiableAt (by simp)
  have hβ0 : DifferentiableAt ℝ β (f (t,y)) := by
    rw [hfb]
    exact (hα b (c b) hc hVB).differentiableAt (by simp)
  have hdt :
      HasDerivAt (fun s:ℝ↦W (s,f (t,y))) (extDeriv β (f (t,y))) t := by
    rw [hfb,actualChartExterior_center 1 α b]
    let dc : E→L[ℝ]E := mfderiv IE IE c.symm (c b)
    let L : A₂→L[ℝ]A₂ := ContinuousAlternatingMap.compContinuousLinearMapCLM dc
    let curve : ℝ→A₂ := fun s↦P s b
    let diff : A₂ := Form.exteriorDerivative α b
    have hSrcD : HasDerivAt curve diff t := (hTime t ht b hBv).2
    have hOp : HasFDerivAt (L:A₂→A₂) L (curve t) := L.hasFDerivAt
    have hd : HasDerivAt (fun s:ℝ↦L (curve s)) (L diff) t :=
      hOp.comp_hasDerivAt t hSrcD
    have hEq (s:ℝ) : W (s,c b)=L (P s b) := by
      change (P s (c.symm (c b))).compContinuousLinearMap dc=(P s b).compContinuousLinearMap dc
      rw [hC]
    have hEq' : Form.inChart (Form.exteriorDerivative α) b (c b)=L (Form.exteriorDerivative α b) := by
      change (Form.exteriorDerivative α (c.symm (c b))).compContinuousLinearMap dc = _
      rw [hC]
      rfl
    rw [hEq']
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  have hCL : extDeriv (fun z:E↦W (t,z)) (f (t,y))=0 := by
    rw [hfb]
    change extDeriv (Form.inChart (P t) b) (c b)=0
    rw [actualChartExterior_center]
    change (Form.exteriorDerivative (P t) (c.symm (c b))).compContinuousLinearMap
      (mfderiv IE IE c.symm (c b))=0
    rw [hC,(hTime t ht b hBv).1]
    rfl
  have hUi : r.symm y∈U := by rw [hr]; exact ha
  have hBi : F (t,r.symm y)∈c.source := by rw [hr]; exact hb
  have hNearU : ∀ᶠ z:E in 𝓝 y,z∈r.target ∧ r.symm z∈U :=
    (r.continuousOn_symm.isOpen_inter_preimage r.open_target hU).mem_nhds ⟨hy,hUi⟩
  have hfCont : ContinuousOn (fun z:E↦F (t,r.symm z)) r.target :=
    hF.continuous.comp_continuousOn (continuous_const.continuousOn.prodMk r.continuousOn_symm)
  have hNearC : ∀ᶠ z:E in 𝓝 y,z∈r.target ∧ F (t,r.symm z)∈c.source :=
    (hfCont.isOpen_inter_preimage r.open_target c.open_source).mem_nhds ⟨hy,hBi⟩
  have hNeg' : ∀ᶠ z in 𝓝 y,DifferentiableAt ℝ f (t,z) ∧
      ∀u:E,W (t,f (t,z)) (Fin.cons (fderiv ℝ f (t,z) (1,0)) (fun _↦u))=
        -β (f (t,z)) (fun _↦u) := by
    filter_upwards [hNearU,hNearC] with z hzU hzC
    refine ⟨(actualMovingNativeFlowCoordinate_contDiffAt F hF a b t z hzU.1 hzC.2).differentiableAt (by simp),?_⟩
    intro u
    let q := F (t,r.symm z)
    let j : E→L[ℝ]E := mfderiv IE IE c q
    have hh : f (t,z)=c q := rfl
    have hJ := actualMovingNativeFlowCoordinate_time F hF a b t z hzU.1 hzC.2
    change fderiv ℝ f (t,z) (1,0) =
      j ((mfderiv IR IE (fun s:ℝ↦F (s,r.symm z)) t:ℝ→L[ℝ]E) (1:ℝ)) at hJ
    have hqV := hStay _ hzU.2 t ht
    rw [hqV.2] at hJ
    have hCo := actualChartContraction (P t) α b q hzC.2 (vel t q) (hNeg t ht q hqV.1)
    rw [hh,hJ]
    change ((Form.inChart (P t) b (c q)).curryLeft (j (vel t q))) (fun _↦u) =
      -(Form.inChart α b (c q)) (fun _↦u)
    exact congrArg (fun A:A₁↦A (fun _↦u)) hCo
  let J : E→L[ℝ]E := mfderiv IE IE (r:M→E) a
  let w : Fin 2→E := fun i↦J (v i)
  have hd := movingCylinderHorizontal_hasDerivAt_zero f W β t y hF0 hW0 hβ0 hdt hCL hNeg' w
  have hpath : Continuous (fun s:ℝ↦F (s,a)) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hNC : ∀ᶠ s in 𝓝 t,F (s,a)∈c.source :=
    hpath.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hb)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hNC] with s hs
  have hh := actualMovingNativeFlowCoordinate_observe F hF (P s) a b s hs v
  have hFs := (actualMovingNativeFlowCoordinate_contDiffAt F hF a b s y hy
    (hr.symm ▸ hs)).differentiableAt (by simp)
  exact hh.symm.trans (movingCylinder_horizontal_eval f W β s y hFs w).symm

/-- Closed-unit pullback constancy for the actual native flow on its
actual common initial domain. Both endpoint forms are evaluated on
all tangent arguments at the original point. -/
theorem actualNativeMoserPencil_pullback_constant
    (P:ℝ→Form E M 2) (α:Form E M 1)
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F)
    (U V:Set M) (hU:IsOpen U)
    (vel:ℝ→M→E)
    (hW:∀(p:M)(t:ℝ)(x:E),x∈(chartAt E p).target→(chartAt E p).symm x∈V→
      ContDiffAt ℝ ∞ (fun z:ℝ×E↦Form.inChart (P z.1) p z.2) (t,x))
    (hα:∀(p:M)(x:E),x∈(chartAt E p).target→(chartAt E p).symm x∈V→
      ContDiffAt ℝ ∞ (Form.inChart α p) x)
    (hStay:∀a∈U,∀t∈T,F (t,a)∈V ∧
      (mfderiv IR IE (fun s:ℝ↦F (s,a)) t:ℝ→L[ℝ]E) (1:ℝ)=vel t (F (t,a)))
    (hNeg:∀t∈T,∀b∈V,∀v:E,Form.eval₂ (P t) b (vel t b) v= -Form.eval₁ α b v)
    (hTime:∀t∈T,∀b∈V,Form.exteriorDerivative (P t) b=0 ∧
      HasDerivAt (fun s:ℝ↦(show A₂ from P s b)) (Form.exteriorDerivative α b) t)
    (a:M) (ha:a∈U) (t:ℝ) (ht:t∈T) :
    Form.pullback (E:=E) (F:=E) (fun p:M↦F (t,p)) (P t) a=
      Form.pullback (E:=E) (F:=E) (fun p:M↦F (0,p)) (P 0) a := by
  apply ContinuousAlternatingMap.ext
  intro v
  let f : ℝ→ℝ := fun s↦Form.pullback (E:=E) (F:=E) (fun p:M↦F (s,p)) (P s) a v
  have hD (s:ℝ) (hs:s∈T) : HasDerivAt f 0 s :=
    actualNativeMoserObserved_hasDerivAt_zero P α F hF U V hU vel hW hα hStay hNeg hTime a ha s hs v
  exact scalarUnitTimeConstant f
    (fun s hs↦(hD s hs).continuousAt.continuousWithinAt)
    (fun s hs↦hD s ⟨hs.1.le,hs.2.le⟩) t ht


#print axioms actualNativeMoserObserved_hasDerivAt_zero
#print axioms actualNativeMoserPencil_pullback_constant
end CannasHarness.Chapter28ActualNativeMoserPencilTransport

import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMovingNativeMoserCoordinates
open CannasHarness.Smooth

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod IR IE)
local notation "IF" => 𝓘(ℝ,ℝ×E)

def actualMovingNativeFlowCoordinate (F:ℝ×M→M) (a b:M) (z:ℝ×E) : E :=
  (chartAt E b) (F (z.1,(chartAt E a).symm z.2))

/-- Actual two fixed atlas charts coordinate the original moving
map near any given spacetime point. -/
theorem actualMovingNativeFlowCoordinate_contDiffAt
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F) (a b:M) (t:ℝ) (y:E)
    (hy:y∈(chartAt E a).target)
    (hb:F (t,(chartAt E a).symm y)∈(chartAt E b).source) :
    ContDiffAt ℝ ∞ (actualMovingNativeFlowCoordinate (E:=E) F a b) (t,y) := by
  let r := chartAt E a
  let c := chartAt E b
  have hr : ContMDiffAt IE IE ∞ r.symm y :=
    (contMDiffOn_chart_symm (I:=IE) y hy).contMDiffAt (r.open_target.mem_nhds hy)
  have hc : ContMDiffAt IE IE ∞ c (F (t,r.symm y)) :=
    (contMDiffOn_chart (I:=IE) _ hb).contMDiffAt (c.open_source.mem_nhds hb)
  have hf : ContMDiffAt IF IR ∞ (@Prod.fst ℝ E) (t,y) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.contMDiffAt
  have hs : ContMDiffAt IF IE ∞ (@Prod.snd ℝ E) (t,y) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff.contMDiffAt
  have hp : ContMDiffAt IF IP ∞ (fun z:ℝ×E↦(z.1,r.symm z.2)) (t,y) :=
    hf.prodMk (hr.comp _ hs)
  exact (hc.comp (t,y) (hF.contMDiffAt.comp (t,y) hp)).contDiffAt

/-- The true unit-time chart derivative of the moving map. -/
theorem actualMovingNativeFlowCoordinate_time
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F) (a b:M) (t:ℝ) (y:E)
    (hy:y∈(chartAt E a).target)
    (hb:F (t,(chartAt E a).symm y)∈(chartAt E b).source) :
    let p := (chartAt E a).symm y
    let q := F (t,p)
    (fderiv ℝ (actualMovingNativeFlowCoordinate (E:=E) F a b) (t,y)) (1,0)=
      (mfderiv IE IE (chartAt E b:M→E) q:E→L[ℝ]E)
        ((mfderiv IR IE (fun s:ℝ↦F (s,p)) t:ℝ→L[ℝ]E) (1:ℝ)) := by
  let f := actualMovingNativeFlowCoordinate (E:=E) F a b
  let p := (chartAt E a).symm y
  let q := F (t,p)
  let c := chartAt E b
  have hf := actualMovingNativeFlowCoordinate_contDiffAt F hF a b t y hy hb
  have hγ : ContMDiff IR IE ∞ (fun s:ℝ↦F (s,p)) :=
    hF.comp (contMDiff_id.prodMk contMDiff_const)
  have hM := (hγ.mdifferentiable (by simp) t).hasMFDerivAt
  have hC := ((mdifferentiable_chart (I:=IE) b).mdifferentiableAt hb).hasMFDerivAt
  have h1 : HasDerivAt (fun s:ℝ↦(s,y)) ((1:ℝ),(0:E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h2 := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := ((hC.comp t hM).hasFDerivAt).hasDerivAt
  exact h2.unique h3

/-- Actual chart derivative in each spatial direction. The inverse
source chart, native moving spatial differential, and forward target
chart occur in their necessary order. -/
theorem actualMovingNativeFlowCoordinate_space
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F) (a b:M) (t:ℝ) (y:E)
    (hy:y∈(chartAt E a).target)
    (hb:F (t,(chartAt E a).symm y)∈(chartAt E b).source)
    (u:E) :
    let r := chartAt E a
    let p := r.symm y
    let q := F (t,p)
    (fderiv ℝ (actualMovingNativeFlowCoordinate (E:=E) F a b) (t,y)) (0,u)=
      (mfderiv IE IE (chartAt E b:M→E) q:E→L[ℝ]E)
        ((mfderiv IE IE (fun z:M↦F (t,z)) p:E→L[ℝ]E)
          ((mfderiv IE IE r.symm y:E→L[ℝ]E) u)) := by
  let f := actualMovingNativeFlowCoordinate (E:=E) F a b
  let r := chartAt E a
  let c := chartAt E b
  let p := r.symm y
  have hf := actualMovingNativeFlowCoordinate_contDiffAt F hF a b t y hy hb
  have hS : ContMDiff IE IE ∞ (fun z:M↦F (t,z)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hMd := (hS.mdifferentiable (by simp) p).hasMFDerivAt
  have hC := ((mdifferentiable_chart (I:=IE) b).mdifferentiableAt hb).hasMFDerivAt
  have hR := ((mdifferentiable_chart (I:=IE) a).mdifferentiableAt_symm hy).hasMFDerivAt
  have h1 : HasFDerivAt (fun z:E↦(t,z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have h2 := (hf.differentiableAt (by simp)).hasFDerivAt.comp y h1
  have h3 := (hC.comp y (hMd.comp y hR)).hasFDerivAt
  exact congrArg (fun L:E→L[ℝ]E↦L u) (h2.unique h3)

/-- The coordinate observation is the actual native tensor pullback,
at the original point and on arbitrary two actual native tangents. -/
theorem actualMovingNativeFlowCoordinate_observe
    (F:ℝ×M→M) (hF:ContMDiff IP IE ∞ F) (B:Form E M 2)
    (a b:M) (t:ℝ) (hb:F (t,a)∈(chartAt E b).source) (v:Fin 2→E) :
    let r := chartAt E a
    let y := r a
    let f := actualMovingNativeFlowCoordinate (E:=E) F a b
    let j : E→L[ℝ]E := mfderiv IE IE (r:M→E) a
    Form.inChart B b (f (t,y)) (fun i:Fin 2↦fderiv ℝ f (t,y) (0,j (v i)))=
      Form.pullback (fun z:M↦F (t,z)) B a v := by
  let r := chartAt E a
  let c := chartAt E b
  let y := r a
  let f := actualMovingNativeFlowCoordinate (E:=E) F a b
  let q := F (t,a)
  let j : E→L[ℝ]E := mfderiv IE IE (r:M→E) a
  let d : E→L[ℝ]E := mfderiv IE IE (c:M→E) q
  let inv : E→L[ℝ]E := mfderiv IE IE c.symm (c q)
  have ha : a∈r.source := mem_chart_source E a
  have hy : y∈r.target := r.map_source ha
  have hR : r.symm y=a := r.left_inv ha
  have hq : f (t,y)=c q := by
    change c (F (t,r.symm y))=c q
    rw [hR]
  have hb' : F (t,r.symm y)∈c.source := hR.symm ▸ hb
  have hId : (mfderiv IE IE r.symm y:E→L[ℝ]E).comp j=ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=IE) a).symm_comp_deriv ha
  have hId' : inv.comp d=ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=IE) b).symm_comp_deriv hb
  have hL (u:E) : fderiv ℝ f (t,y) (0,j u)=
      d ((mfderiv IE IE (fun z:M↦F (t,z)) a:E→L[ℝ]E) u) := by
    have h := actualMovingNativeFlowCoordinate_space F hF a b t y hy hb' (j u)
    let jr : E→L[ℝ]E := mfderiv IE IE r.symm y
    let Df : M→E→L[ℝ]E := fun z↦mfderiv IE IE (fun w:M↦F (t,w)) z
    let Dc : M→E→L[ℝ]E := fun z↦mfderiv IE IE c z
    have h' : fderiv ℝ f (t,y) (0,j u)=Dc (F (t,r.symm y)) (Df (r.symm y) (jr (j u))) := h
    rw [hR] at h'
    have hv : jr (j u)=u := congrArg (fun L:E→L[ℝ]E↦L u) hId
    rw [hv] at h'
    exact h'
  change Form.inChart B b (f (t,y)) (fun i↦fderiv ℝ f (t,y) (0,j (v i)))=_
  rw [hq]
  change (B (c.symm (c q))) (fun i↦inv (fderiv ℝ f (t,y) (0,j (v i))))=
    B q (fun i↦(mfderiv IE IE (fun z:M↦F (t,z)) a:E→L[ℝ]E) (v i))
  rw [c.left_inv hb]
  congr 1
  funext i
  rw [hL]
  exact congrArg (fun L:E→L[ℝ]E↦L ((mfderiv IE IE (fun z:M↦F (t,z)) a:E→L[ℝ]E) (v i))) hId'

#print axioms actualMovingNativeFlowCoordinate_contDiffAt
#print axioms actualMovingNativeFlowCoordinate_time
#print axioms actualMovingNativeFlowCoordinate_space
#print axioms actualMovingNativeFlowCoordinate_observe
end CannasHarness.Chapter28ActualMovingNativeMoserCoordinates

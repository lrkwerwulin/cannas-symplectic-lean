import CannasHarness.Chapter18ActualSmoothHomotopyClockDifferentiation
import CannasHarness.Chapter18ActualLocalClosedContractionFlowEquivalence

/-! Actual chart cylinder of an arbitrary homotopy with an open
spatial domain. The clock kernel is the original native one-form
evaluated on its actual native time derivative. Horizontal readout
uses the true derivative of each map and of the inverse chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch18RadialPrimitive
open Ch18ActualFlowPreservation

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Z" => (E×ℝ)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "clock" => ((0,1):Z)
local notation "space" => (fun u : E => ((u,0):Z))

def actualHomotopyChartMap (H : ℝ×M→N) (p : M) : Z→N :=
  fun q => H (q.2,(chartAt E p).symm q.1)

def actualHomotopyChartOneForm (a : Form F N 1) (H : ℝ×M→N) (p : M) :
    Z→Z [⋀^Fin 1]→L[ℝ]ℝ :=
  Form.pullback (E:=Z) (actualHomotopyChartMap (E:=E) H p) a

def actualNativeHomotopyClockKernel (a : Form F N 1) (H : ℝ×M→N) (x : M) (t : ℝ) : ℝ :=
  Form.eval₁ a (H (t,x)) (mfderiv IR IF (fun r : ℝ => H (r,x)) t (1:ℝ))

def actualNativeHomotopyClockIntegral (a : Form F N 1) (H : ℝ×M→N) (x : M) : ℝ :=
  ∫ t in (0:ℝ)..1, actualNativeHomotopyClockKernel a H x t

omit [IsManifold IF ∞ N] in
theorem actual_homotopy_chart_map_smoothOn
    (H : ℝ×M→N) {U : Set M}
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) (p : M) :
    ContMDiffOn IZ IF ∞ (actualHomotopyChartMap (E:=E) H p)
      (actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ)) := by
  let c := chartAt E p
  let V := actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ)
  have h1 : ContMDiff IZ IE ∞ (Prod.fst : Z→E) :=
    (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contMDiff
  have h2 : ContMDiff IZ IR ∞ (Prod.snd : Z→ℝ) :=
    (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contMDiff
  have hc : ContMDiffOn IZ IE ∞ (c.symm ∘ Prod.fst) V :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).comp h1.contMDiffOn (fun _ hz => hz.1.1)
  exact hH.comp (h2.contMDiffOn.prodMk hc) (fun _ hz => ⟨mem_univ _,hz.1.2⟩)

omit [IsManifold IF ∞ N] in
theorem actual_homotopy_chart_clock_readout
    (a : Form F N 1) (H : ℝ×M→N) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) (p : M)
    (y : E) (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p U) (t : ℝ) :
    oneFormHomotopyClockFunction (actualHomotopyChartOneForm a H p) (y,t) =
      actualNativeHomotopyClockKernel a H ((chartAt E p).symm y) t := by
  let c := chartAt E p
  let f : Z→N := actualHomotopyChartMap (E:=E) H p
  let A := actualHomotopyChartOneForm (E:=E) a H p
  let j : ℝ→Z := fun r => (y,r)
  have hV := (actual_local_flow_spatial_chart_open (E:=E) p U hU).prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hq : (y,t)∈actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ) := ⟨hy,mem_univ _⟩
  have hF := (actual_homotopy_chart_map_smoothOn H hH p).contMDiffAt (hV.mem_nhds hq)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ E ℝ) t :=
    hasFDerivAt_prodMk_right y t
  have h := mfderiv_comp (f:=j) (g:=f) t (hF.mdifferentiableAt (by simp))
    hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at h
  have ht : mfderiv IZ IF f (y,t) clock = mfderiv IR IF (fun r : ℝ => H (r,c.symm y)) t (1:ℝ) :=
    DFunLike.congr_fun h.symm (1:ℝ)
  change nativeOneFormCovector A (y,t) clock=_
  rw [nativeOneFormCovector_eval]
  change a (f (y,t)) (mfderiv IZ IF f (y,t) ∘ (![clock] : Fin 1→Z)) =
    a (f (y,t)) ![mfderiv IR IF (fun r : ℝ => H (r,c.symm y)) t (1:ℝ)]
  congr 1
  funext i
  fin_cases i
  exact ht

omit [IsManifold IF ∞ N] in
theorem actual_homotopy_chart_horizontal_readout
    (a : Form F N 1) (H : ℝ×M→N) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) (p : M)
    (y : E) (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p U) (t : ℝ) (u : E) :
    oneFormHomotopyHorizontalTrace (actualHomotopyChartOneForm a H p) t y u =
      Form.eval₁ a (H (t,(chartAt E p).symm y))
        (mfderiv IE IF (fun z : M => H (t,z)) ((chartAt E p).symm y)
          (mfderiv IE IE (chartAt E p).symm y u)) := by
  let c := chartAt E p
  let f : Z→N := actualHomotopyChartMap (E:=E) H p
  let g : M→N := fun z => H (t,z)
  let A := actualHomotopyChartOneForm (E:=E) a H p
  let j : E→Z := fun z => (z,t)
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let L : E→L[ℝ]F := mfderiv IE IF g (c.symm y)
  have hV := (actual_local_flow_spatial_chart_open (E:=E) p U hU).prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hq : (y,t)∈actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ) := ⟨hy,mem_univ _⟩
  have hF := (actual_homotopy_chart_map_smoothOn H hH p).contMDiffAt (hV.mem_nhds hq)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ E ℝ) y :=
    hasFDerivAt_prodMk_left y t
  have hl := mfderiv_comp (f:=j) (g:=f) y (hF.mdifferentiableAt (by simp))
    hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at hl
  have hc : ContMDiffAt IE IE ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).contMDiffAt (c.open_target.mem_nhds hy.1)
  have hgs : ContMDiffOn IE IF ∞ g U :=
    hH.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => ⟨mem_univ _,hz⟩)
  have hg := hgs.contMDiffAt (hU.mem_nhds hy.2)
  have hr := mfderiv_comp (f:=c.symm) (g:=g) y
    (hg.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have he : f ∘ j=g ∘ c.symm := rfl
  rw [he] at hl
  have hD : (mfderiv IZ IF f (y,t) : Z→L[ℝ]F).comp (ContinuousLinearMap.inl ℝ E ℝ)=L.comp B :=
    hl.symm.trans hr
  change nativeOneFormCovector A (y,t) (space u)=_
  rw [nativeOneFormCovector_eval]
  change a (f (y,t)) (mfderiv IZ IF f (y,t) ∘ (![space u] : Fin 1→Z)) =
    a (f (y,t)) ![L (B u)]
  congr 1
  funext i
  fin_cases i
  exact DFunLike.congr_fun hD u

variable [FiniteDimensional ℝ E]
theorem actual_homotopy_chart_pullback_smooth_and_closed
    (a : Form F N 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    (H : ℝ×M→N) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) (p : M) :
    let V := actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ)
    ContDiffOn ℝ ∞ (actualHomotopyChartOneForm a H p) V ∧
      ∀ q∈V, extDeriv (actualHomotopyChartOneForm a H p) q=0 := by
  let V := actualLocalFlowSpatialChartSet (E:=E) p U×ˢ(univ : Set ℝ)
  let f : Z→N := actualHomotopyChartMap (E:=E) H p
  have hV : IsOpen V := (actual_local_flow_spatial_chart_open (E:=E) p U hU).prod isOpen_univ
  have hS := actual_homotopy_chart_map_smoothOn H hH p
  constructor
  · intro q hq
    exact (Ch27ActualPullback.actual_local_pullback_contDiffAt a haS f hV hS q hq).contDiffWithinAt
  · intro q hq
    have h := Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
      (E:=Z) (F:=F) f hV hS a haS q hq
    rw [Ch16LocalExteriorCalculus.exteriorDerivative_model,actual_native_closed_form_exterior_zero a haC] at h
    exact h

#print axioms actual_homotopy_chart_map_smoothOn
#print axioms actual_homotopy_chart_clock_readout
#print axioms actual_homotopy_chart_horizontal_readout
#print axioms actual_homotopy_chart_pullback_smooth_and_closed
end CannasHarness.Smooth.Ch18RadialPrimitive

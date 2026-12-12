import CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
import CannasHarness.Chapter28ActualOpenVectorInverseWindow
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockAmbientBochner
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOpenVectorInverseWindow

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualSourceCenteredChart_zero (p:M) : actualSourceCenteredChart (E:=E) p p=0 := sub_self _

/-- The literal translated preferred chart has identity native jet at
its actual basepoint; no tangent trivialization is changed. -/
theorem actualSourceCenteredChart_hasMFDerivAt_self (p:M) :
    HasMFDerivAt Iₘ Iₘ (actualSourceCenteredChart (E:=E) p) p (ContinuousLinearMap.id ℝ E) := by
  let e := extChartAt Iₘ p
  have hc : HasMFDerivAt Iₘ Iₘ e p (ContinuousLinearMap.id ℝ E) :=
    ((mdifferentiableAt_extChartAt (I:=Iₘ) (mem_chart_source E p)).hasMFDerivAt).congr_mfderiv
      mfderiv_extChartAt_self
  have ht : HasFDerivAt (fun x:E↦x-chartAt E p p) (ContinuousLinearMap.id ℝ E) (e p) :=
    (hasFDerivAt_id (e p)).sub_const _
  have h := ht.hasMFDerivAt.comp p hc
  have he : (fun x:E↦x-chartAt E p p)∘e=actualSourceCenteredChart (E:=E) p := by
    funext x
    simp only [e,Function.comp_apply,extChartAt_coe,modelWithCornersSelf_coe,id_eq,
      actualSourceCenteredChart]
  rw [he] at h
  exact h.congr_mfderiv (by
    change (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E)=ContinuousLinearMap.id ℝ E
    exact ContinuousLinearMap.id_comp _)

/-- A genuine centered version of the preferred atlas chart, with its
literal inverse, both open domains and both native smoothness laws. -/
def actualSourceCenteredPartialChart (p:M) : PartialDiffeomorph Iₘ Iₘ M E ∞ := by
  let V : Set E := {z|z+chartAt E p p∈(chartAt E p).target}
  let hT : ContMDiff Iₘ Iₘ ∞ (fun z:E↦z+chartAt E p p) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact {
    toFun := actualSourceCenteredChart p
    invFun := actualSourceCenteredInverse p
    source := (chartAt E p).source
    target := V
    map_source' := fun x hx↦by
      change (chartAt E p x-chartAt E p p)+chartAt E p p∈(chartAt E p).target
      rw [sub_add_cancel]
      exact (chartAt E p).map_source hx
    map_target' := fun z hz↦(chartAt E p).map_target hz
    left_inv' := fun _ hx↦actualSourceCenteredInverse_chart p hx
    right_inv' := fun _ hz↦actualSourceCenteredChart_inverse p hz
    open_source := (chartAt E p).open_source
    open_target := (chartAt E p).open_target.preimage (continuous_id.add continuous_const)
    contMDiffOn_toFun := actualSourceCenteredChart_contMDiffOn p
    contMDiffOn_invFun := (show ContMDiffOn Iₘ Iₘ ∞ (chartAt E p).symm (chartAt E p).target from
      contMDiffOn_chart_symm).comp hT.contMDiffOn (fun _ hz↦hz)
  }

variable {K:Type} [Fintype K] [CompleteSpace E]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local instance actualStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Actual compact stock torus Bochner chart from the original
jointly smooth action and an actual fixed point. Both native
directions are smooth on literal open sets. The same source is
invariant for every parameter, the actual native jet at the center
is the identity, and the same derivative representation
intertwines the entire action on the entire chosen window. -/
theorem exists_actualOriginalStockAmbientBochnerChart
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p) :
    ∃ C:PartialDiffeomorph Iₘ Iₘ M E ∞,p∈C.source ∧ C p=0 ∧
      HasMFDerivAt Iₘ Iₘ C p (ContinuousLinearMap.id ℝ E) ∧
      ∀ q∈C.source,∀ g:T,ψ.action g q∈C.source ∧
        C (ψ.action g q)=actualStockOriginalTangentEquiv ψ p hp g (C q) := by
  let U := actualSourceCenteredWindow ψ p
  let F := actualStockOriginalAveragedCoordinate ψ p hp
  obtain ⟨B,h0B,hBU,hB⟩ := exists_actualOpenVectorPartialDiffeomorph F U
    (actualSourceCenteredWindow_open ψ p) (actualStockOriginalAveragedCoordinate_contDiffOn ψ p hp)
    (0:E) (actualSourceCenteredWindow_zero ψ p hp) (ContinuousLinearEquiv.refl ℝ E)
    (actualStockOriginalAveragedCoordinate_hasFDerivAt_zero ψ p hp)
  let a := actualSourceCenteredPartialChart (E:=E) p
  let C₀ := a.trans B
  have hCp : p∈C₀.source := by
    change p∈(chartAt E p).source∩(actualSourceCenteredChart (E:=E) p)⁻¹' B.source
    refine ⟨mem_chart_source E p,?_⟩
    change actualSourceCenteredChart (E:=E) p p∈B.source
    rwa [actualSourceCenteredChart_zero]
  let W := actualSourceActionCore ψ C₀.source
  have hW : IsOpen W := actualSourceActionCore_isOpen ψ C₀.open_source
  have hWsmall : W⊆C₀.source := actualSourceActionCore_subset ψ C₀.source
  let aC := C₀.toOpenPartialHomeomorph.restrOpen W hW
  let C : PartialDiffeomorph Iₘ Iₘ M E ∞ :=
    { toPartialEquiv := aC.toPartialEquiv
      open_source := aC.open_source
      open_target := aC.open_target
      contMDiffOn_toFun := C₀.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := C₀.contMDiffOn_invFun.mono inter_subset_left }
  have hSource : C.source=W := inter_eq_right.mpr hWsmall
  have hMem : p∈C.source := by
    rw [hSource]
    exact fun g↦(hp g).symm ▸ hCp
  have hVisible (q:M) (hq:q∈C.source) :
      q∈(chartAt E p).source ∧ actualSourceCenteredChart (E:=E) p q∈B.source := by
    exact hWsmall (hSource ▸ hq)
  have hFormula (q:M) (hq:q∈C.source) : C q=F (actualSourceCenteredChart (E:=E) p q) :=
    (hB (hVisible q hq).2).symm
  have hpC : C p=0 := by
    rw [hFormula p hMem,actualSourceCenteredChart_zero]
    exact actualStockOriginalAveragedCoordinate_zero ψ p hp
  have hMF : HasMFDerivAt Iₘ Iₘ C p (ContinuousLinearMap.id ℝ E) := by
    have hFD : HasFDerivAt F (ContinuousLinearMap.id ℝ E) (actualSourceCenteredChart (E:=E) p p) := by
      rw [actualSourceCenteredChart_zero]
      exact actualStockOriginalAveragedCoordinate_hasFDerivAt_zero ψ p hp
    have h := hFD.hasMFDerivAt.comp p (actualSourceCenteredChart_hasMFDerivAt_self (E:=E) p)
    have h' : HasMFDerivAt Iₘ Iₘ (F∘actualSourceCenteredChart (E:=E) p) p
        (ContinuousLinearMap.id ℝ E) :=
      h.congr_mfderiv (by
        change (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E)=ContinuousLinearMap.id ℝ E
        exact ContinuousLinearMap.id_comp _)
    exact h'.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hMem) hFormula)
  refine ⟨C,hMem,hpC,hMF,?_⟩
  intro q hq g
  have hgq : ψ.action g q∈C.source := by
    rw [hSource]
    have hqW : q∈W := hSource ▸ hq
    exact actualSourceActionCore_invariant ψ C₀.source g hqW
  refine ⟨hgq,?_⟩
  have hInner : actualSourceCenteredAction ψ p (actualSourceCenteredChart (E:=E) p q,g)=
      actualSourceCenteredChart (E:=E) p (ψ.action g q) := by
    unfold actualSourceCenteredAction
    rw [show actualSourceCenteredInverse (E:=E) p (actualSourceCenteredChart (E:=E) p q)=q from
      actualSourceCenteredInverse_chart p (hVisible q hq).1]
  rw [hFormula (ψ.action g q) hgq,hFormula q hq,←hInner]
  exact actualStockOriginalAveragedCoordinate_equivariant ψ p hp (hBU (hVisible q hq).2) g

#print axioms actualSourceCenteredChart_hasMFDerivAt_self
#print axioms actualSourceCenteredPartialChart
#print axioms exists_actualOriginalStockAmbientBochnerChart
end CannasHarness.Chapter28ActualOriginalStockAmbientBochner

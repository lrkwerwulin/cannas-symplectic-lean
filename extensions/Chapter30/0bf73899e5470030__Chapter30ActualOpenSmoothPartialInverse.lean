import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The true inverse-function construction on a GIVEN open C∞
domain. Having C∞ at a single point does not supply a common C∞
neighborhood, so the open-domain hypotheses are kept exact. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeOpenInverse

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- A native partial diffeomorphism with the literal forward map.
Smoothness of the inverse is verified throughout its actual open
target by the open set of invertible derivatives. -/
theorem exists_actual_open_partial_inverse [CompleteSpace E]
    (f : E→F) {x : E} {U : Set E} (hU : IsOpen U) (hx : x∈U)
    (hf : ContDiffOn ℝ ∞ f U) (L : E≃L[ℝ]F) (hD : HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ C : PartialDiffeomorph IE IF E F ∞,
      x∈C.source ∧ C.source⊆U ∧ (C : E→F)=f := by
  let h0 := hf.contDiffAt (hU.mem_nhds hx)
  let e := h0.toOpenPartialHomeomorph f hD (by simp)
  have he : x∈e.source := h0.mem_toOpenPartialHomeomorph_source hD (by simp)
  let V := U ∩ fderiv ℝ f ⁻¹' range (fun A : E≃L[ℝ]F=>A.toContinuousLinearMap)
  have hV : IsOpen V := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU ContinuousLinearEquiv.isOpen
  have hxV : x∈V := ⟨hx,⟨L,hD.fderiv.symm⟩⟩
  let c := e.restrOpen V hV
  have hC (y : E) (hy : y∈c.source) : y∈V := hy.2
  have hIn : ContDiffOn ℝ ∞ c.symm c.target := by
    intro t ht
    have htc : c.symm t∈c.source := c.map_target ht
    have hy := hC _ htc
    have hAt : ContDiffAt ℝ ∞ (c : E→F) (c.symm t) :=
      hf.contDiffAt (hU.mem_nhds hy.1)
    obtain ⟨A,hA⟩ := hy.2
    have hF := (hAt.differentiableAt (by simp)).hasFDerivAt
    change (A : E→L[ℝ]F)=fderiv ℝ c (c.symm t) at hA
    exact (c.contDiffAt_symm ht (hA.symm ▸ hF) hAt).contDiffWithinAt
  let C : PartialDiffeomorph IE IF E F ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := (hf.mono (fun y hy=>(hC y hy).1)).contMDiffOn
      contMDiffOn_invFun := hIn.contMDiffOn }
  exact ⟨C,⟨he,hxV⟩,fun y hy=>(hC y hy).1,rfl⟩

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

omit [IsManifold IE ∞ M] in
private theorem native_selfModel_extChart_eq (p : M) :
    extChartAt IE p=(chartAt E p).toPartialEquiv := by
  simp [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv]

private def native_selfModel_chart (p : M) : PartialDiffeomorph IE IE M E ∞ :=
  let c := chartAt E p
  { toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := contMDiffOn_chart (I:=IE)
    contMDiffOn_invFun := contMDiffOn_chart_symm (I:=IE) }

/-- Native inverse function theorem for a genuine open smooth
domain in boundaryless Banach-model manifolds. Both sides use the
original charted spaces; no supplied smooth inverse. -/
theorem exists_actual_native_open_partial_inverse [CompleteSpace E]
    (f : M→N) {p : M} {U : Set M} (hU : IsOpen U) (hp : p∈U)
    (hf : ContMDiffOn IE IF ∞ f U) (L : E≃L[ℝ]F) (hD : HasMFDerivAt IE IF f p L.toContinuousLinearMap) :
    ∃ C : PartialDiffeomorph IE IF M N ∞,
      p∈C.source ∧ C.source⊆U ∧ EqOn (C : M→N) f C.source := by
  let a := chartAt E p
  let b := chartAt F (f p)
  let c := native_selfModel_chart (E:=E) p
  let d := native_selfModel_chart (E:=F) (f p)
  let g : E→F := b ∘ f ∘ a.symm
  let V := a.target ∩ a.symm ⁻¹' (U ∩ f ⁻¹' b.source)
  have hV : IsOpen V := a.isOpen_inter_preimage_symm
    (hf.continuousOn.isOpen_inter_preimage hU b.open_source)
  have hap : p∈a.source := mem_chart_source E p
  have hbp : f p∈b.source := mem_chart_source F (f p)
  have hV0 : a p∈V := by
    refine ⟨a.map_source hap,?_⟩
    change a.symm (a p)∈U ∩ f ⁻¹' b.source
    rw [a.left_inv hap]
    exact ⟨hp,hbp⟩
  have hs : ContMDiffOn IE IE ∞ a.symm V := c.symm.contMDiffOn.mono inter_subset_left
  have hg : ContDiffOn ℝ ∞ g V :=
    (d.contMDiffOn.comp (hf.comp hs (fun _ hx=>hx.2.1)) (fun _ hx=>hx.2.2)).contDiffOn
  have hG : HasFDerivAt g L.toContinuousLinearMap (a p) := by
    have he := hD.2
    rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ] at he
    simpa only [writtenInExtChartAt,native_selfModel_extChart_eq,OpenPartialHomeomorph.coe_toPartialEquiv,
      OpenPartialHomeomorph.symm_toPartialEquiv] using! he
  obtain ⟨e,he,hEv,hEq⟩ := exists_actual_open_partial_inverse g hV hV0 hg L hG
  let C := c.trans (e.trans d.symm)
  have hBp : e (a p)∈b.target := by
    rw [show e (a p)=g (a p) from congrFun hEq _, show g (a p)=b (f (a.symm (a p))) from rfl,
      a.left_inv hap]
    exact b.map_source hbp
  have hpC : p∈C.source := ⟨hap,he,hBp⟩
  have hv (q : M) (hq : q∈C.source) : a.symm (a q)∈U ∩ f ⁻¹' b.source := (hEv hq.2.1).2
  refine ⟨C,hpC,?_,?_⟩
  · intro q hq
    have h := (hv q hq).1
    rwa [a.left_inv hq.1] at h
  · intro q hq
    have h : f (a.symm (a q))∈b.source := (hv q hq).2
    change b.symm (e (a q))=f q
    rw [show e (a q)=g (a q) from congrFun hEq _,show g (a q)=b (f (a.symm (a q))) from rfl,
      b.left_inv h,a.left_inv hq.1]

#print axioms exists_actual_open_partial_inverse
#print axioms exists_actual_native_open_partial_inverse
end CannasHarness.Smooth.Ch30NativeOpenInverse

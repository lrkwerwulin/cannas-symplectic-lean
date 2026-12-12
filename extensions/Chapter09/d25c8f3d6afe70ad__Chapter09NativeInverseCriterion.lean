import CannasHarness.Chapter09OpenSetInverse
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeInverseCriterion
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def chartPartial (p : X) : PartialDiffeomorph IE IE X E ∞ where
  toPartialEquiv := (chartAt E p).toPartialEquiv
  open_source := (chartAt E p).open_source
  open_target := (chartAt E p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

/-- Native inverse function theorem on a genuine open smooth domain.
The actual local inverse and its smoothness are constructed, not supplied. -/
theorem isLocalDiffeomorphAt_of_hasMFDerivAt {O : Set X} (hO : IsOpen O)
    (f : X→Y) (hf : ContMDiffOn IE IF ∞ f O) (p : X) (hp : p∈O)
    (L : E≃L[ℝ]F) (hD : HasMFDerivAt IE IF f p (L : E→L[ℝ]F)) :
    IsLocalDiffeomorphAt IE IF ∞ f p := by
  let c := chartAt E p
  let d := chartAt F (f p)
  let V := O∩f ⁻¹' d.source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hO d.open_source
  let U := c.target∩c.symm ⁻¹' V
  have hU : IsOpen U := c.isOpen_inter_preimage_symm hV
  have hpU : c p∈U := by
    refine ⟨mem_chart_target E p,?_⟩
    change c.symm (c p)∈V
    rw [c.left_inv (mem_chart_source E p)]
    exact ⟨hp,mem_chart_source F (f p)⟩
  let g := d ∘ f ∘ c.symm
  have hg : ContDiffOn ℝ ∞ g U := by
    have hc : ContMDiffOn IE IE ∞ c.symm U :=
      (contMDiffOn_chart_symm (I := IE) (x := p)).mono inter_subset_left
    have hfc : ContMDiffOn IE IF ∞ (f ∘ c.symm) U :=
      hf.comp hc (fun _ hx=>hx.2.1)
    have hdc : ContMDiffOn IE IF ∞ g U :=
      (contMDiffOn_chart (I := IF) (x := f p)).comp hfc (fun _ hx=>hx.2.2)
    exact contMDiffOn_iff_contDiffOn.mp hdc
  have hDg : HasFDerivAt g (L : E→L[ℝ]F) (c p) := by
    simpa only [g,c,d,writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,range_id,
      Function.comp_id,Function.id_comp,hasFDerivWithinAt_univ] using hD.2
  obtain ⟨e,he,heU,heq⟩ := Ch09OpenSetInverse.exists_partialDiffeomorph hU g hg (c p) hpU L hDg
  let a := chartPartial (E := E) p
  let b := (chartPartial (E := F) (f p)).symm
  let r := a.trans (e.trans b)
  have hcenter : e (a p)=d (f p) := by
    rw [heq]
    change d (f (c.symm (c p)))=d (f p)
    rw [c.left_inv (mem_chart_source E p)]
  refine ⟨r,?_,?_⟩
  · change p∈a.source ∧ a p∈e.source ∧ e (a p)∈b.source
    exact ⟨mem_chart_source E p,he,hcenter ▸ mem_chart_target F (f p)⟩
  · intro x hx
    have hcx : x∈c.source := hx.1
    have hxU : c x∈U := heU hx.2.1
    symm
    change d.symm (e (c x))=f x
    rw [heq]
    change d.symm (d (f (c.symm (c x))))=f x
    rw [c.left_inv hcx]
    apply d.left_inv
    have h := hxU.2.2
    change f (c.symm (c x))∈d.source at h
    rwa [c.left_inv hcx] at h

#print axioms isLocalDiffeomorphAt_of_hasMFDerivAt
end CannasHarness.Smooth.Ch09NativeInverseCriterion

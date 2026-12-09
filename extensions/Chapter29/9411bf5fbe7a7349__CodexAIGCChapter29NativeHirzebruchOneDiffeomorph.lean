import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneSmoothAtlas
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneSqrtBridge
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The actual H₁ reduction and the independently constructed
homogeneous blow-up are diffeomorphic via the already verified
incidence map. Both directions use the exact positive pivot
normalization, not a transported atlas or a chosen equivalence. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)

theorem hirzOneIncidenceHomeomorph_contMDiff :
    ContMDiff Iₚ Iₚ ∞ hirzOneIncidenceHomeomorph := by
  intro q
  obtain ⟨⟨i,j⟩,hq⟩ := hirzPivotCharts_cover 1 q
  let e := hirzPivotChart 1 i j
  let f : HirzPivotParams → HirzOneIncidence := hirzBlowupParam i j ∘ hirzOnePivotBridge i j
  have hf : ContMDiff Iₚ Iₚ ∞ f :=
    (hirzBlowupParam_contMDiff i j).comp (hirzOnePivotBridge_contDiff i j).contMDiff
  have he : ContMDiffAt Iₚ Iₚ ∞ e q :=
    (hirzPivotChart_contMDiffOn 1 i j _ hq).contMDiffAt (e.open_source.mem_nhds hq)
  apply ((hf.contMDiffAt (x := e q)).comp q he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hq] with q' hq'
  have h := e.left_inv hq'
  change (hirzPivotChart 1 i j).symm (e q') = _ at h
  rw [hirzPivotChart_symm] at h
  change hirzOneIncidenceHomeomorph q' = f (e q')
  calc
    _ = hirzOneIncidenceHomeomorph (hirzPivotClass 1 i j (e q')) :=
      congrArg hirzOneIncidenceHomeomorph h.symm
    _ = _ := hirzOneIncidenceHomeomorph_pivotBridge i j (e q')

theorem hirzOneIncidenceHomeomorph_symm_contMDiff :
    ContMDiff Iₚ Iₚ ∞ hirzOneIncidenceHomeomorph.symm := by
  intro p
  obtain ⟨⟨i,j⟩,hp⟩ := hirzBlowupDomains_cover p
  let e := hirzBlowupRead i j
  let f := hirzPivotClass 1 i j ∘ (hirzOnePivotBridge i j).symm
  have hf : ContMDiff Iₚ Iₚ ∞ f :=
    (hirzPivotClass_contMDiff 1 i j).comp (hirzOnePivotBridge_symm_contDiff i j).contMDiff
  have he : ContMDiffAt Iₚ Iₚ ∞ e p :=
    (hirzBlowupRead_contMDiffOn i j _ hp).contMDiffAt ((hirzBlowupDomain_isOpen i j).mem_nhds hp)
  apply ((hf.contMDiffAt (x := e p)).comp p he).congr_of_eventuallyEq
  filter_upwards [(hirzBlowupDomain_isOpen i j).mem_nhds hp] with p' hp'
  change hirzOneIncidenceHomeomorph.symm p' = f (e p')
  apply hirzOneIncidenceHomeomorph.injective
  change hirzOneIncidenceHomeomorph (hirzOneIncidenceHomeomorph.symm p') =
    hirzOneIncidenceHomeomorph (hirzPivotClass 1 i j ((hirzOnePivotBridge i j).symm (e p')))
  rw [Homeomorph.apply_symm_apply,hirzOneIncidenceHomeomorph_pivotBridge,Equiv.apply_symm_apply]
  exact (hirzBlowupParam_read p' i j hp').symm

/-- Actual real smooth identification on the independently installed
blow-up incidence manifold. No comparison of symplectic forms is made. -/
def hirzOneIncidenceDiffeomorph : HirzQuotient 1 ≃ₘ⟮Iₚ,Iₚ⟯ HirzOneIncidence where
  toEquiv := hirzOneIncidenceHomeomorph.toEquiv
  contMDiff_toFun := hirzOneIncidenceHomeomorph_contMDiff
  contMDiff_invFun := hirzOneIncidenceHomeomorph_symm_contMDiff

end CannasHarness.Delzant.Ch29Hirzebruch

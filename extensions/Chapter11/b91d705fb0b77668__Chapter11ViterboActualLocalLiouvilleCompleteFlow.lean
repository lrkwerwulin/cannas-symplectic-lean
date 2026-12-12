import CannasHarness.Chapter07ActualCompactSpatialCutoff
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! Extend the genuine local Euclidean Liouville field by a single
smooth compactly supported cutoff. Its actual complete native
flow supplies both signed time and genuine jointly smooth
dependence. The coefficients and derivative on a whole open
neighborhood of the original compact hypersurface are unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 430000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualLocalLiouvilleCompleteFlow
open CannasHarness.Chapter07ActualCompactSpatialCutoff
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def actual_viterbo_euclidean_smooth_vector_field (V : E→E) (hV : ContDiff ℝ ∞ V) :
    SmoothVectorField E E := by
  let g : E→ModelProd E E := fun x=>(x,V x)
  have hg : ContMDiff IE (IE).tangent ∞ g := by
    change ContMDiff IE (ModelWithCorners.prod IE IE) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk hV).contMDiff
  have h : ContMDiff (IE).tangent (IE).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IE).symm : ModelProd E E→TangentBundle IE E) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨V,h.comp hg⟩

theorem actual_viterbo_euclidean_product_manifold_smooth_iff (P : ℝ×E→E) :
    ContMDiff (ModelWithCorners.prod IR IE) IE ∞ P ↔ ContDiff ℝ ∞ P := by
  have he : ContMDiff 𝓘(ℝ,ℝ×E) IE ∞ P ↔
      ContMDiff (ModelWithCorners.prod IR IE) IE ∞ P := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
  exact ⟨fun h=>(he.mpr h).contDiff,fun h=>he.mp h.contMDiff⟩

variable [FiniteDimensional ℝ E]

theorem actual_viterbo_local_smooth_field_has_compact_complete_extension
    (V : E→E) {W K : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ ∞ V W)
    (hK : IsCompact K) (hKW : K⊆W) :
    ∃ (U : Set E) (Y : E→E) (P : ℝ×E→E),IsOpen U ∧ K⊆U ∧ U⊆W ∧
      ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧ EqOn Y V U ∧
      EqOn (fderiv ℝ Y) (fderiv ℝ V) U ∧ ContDiff ℝ ∞ P ∧
      (∀x,P (0,x)=x) ∧ (∀t x,HasDerivAt (fun s : ℝ=>P (s,x)) (Y (P (t,x))) t) := by
  obtain ⟨A,χ,hA,hKA,hχ,hχC,hχW,hχ₁⟩ := exists_actual_model_compact_cutoff hK hW hKW
  let U := A∩W
  have hU : IsOpen U := hA.inter hW
  let Y : E→E := fun x=>χ x • V x
  have hSmooth : ContDiff ℝ ∞ Y := by
    have hYw : ContDiffOn ℝ ∞ Y W := hχ.contDiffOn.smul hV
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈W
    · exact (hYw x hx).contDiffAt (hW.mem_nhds hx)
    · have hz : x∈(tsupport χ)ᶜ := fun hn=>hx (hχW hn)
      have hOpen : IsOpen (tsupport χ)ᶜ :=
        (show IsClosed (tsupport χ) from isClosed_closure).isOpen_compl
      have hEq : Y=ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [hOpen.mem_nhds hz] with y hy
        have hy₀ := notMem_support.mp (fun h=>hy (subset_tsupport χ h))
        change χ y • V y=0
        rw [hy₀,zero_smul]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hEq
  have hC : HasCompactSupport Y := by
    apply hχC.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    change Y x≠0 at hx
    change χ x≠0
    intro h
    exact hx (by change χ x • V x=0; rw [h,zero_smul])
  let Z := actual_viterbo_euclidean_smooth_vector_field Y hSmooth
  have hZ : IsCompact (closure {x | Z.atPoint x≠0}) := by
    change IsCompact (closure {x | Y x≠0})
    exact hC
  obtain ⟨F,hF⟩ := actual_native_smooth_compactly_supported_complete_flow Z hZ
  let P : ℝ×E→E := fun z=>F.eval (z.2,z.1)
  have hP : ContDiff ℝ ∞ P := by
    have hs : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ P :=
      hF.comp (contMDiff_snd.prodMk contMDiff_fst)
    exact (actual_viterbo_euclidean_product_manifold_smooth_iff P).mp hs
  have hEq : EqOn Y V U := by
    intro x hx
    change χ x • V x=V x
    rw [hχ₁ x hx.1,one_smul]
  have hD : EqOn (fderiv ℝ Y) (fderiv ℝ V) U := fun x hx=>
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hEq).fderiv_eq
  refine ⟨U,Y,P,hU,subset_inter hKA hKW,inter_subset_right,hSmooth,hC,hEq,hD,
    hP,F.zero,?_⟩
  intro t x
  have h := (F.derivative x t).hasFDerivAt.hasDerivAt
  have h' : HasDerivAt (fun s : ℝ=>P (s,x)) ((1:ℝ)•Y (P (t,x))) t := h
  simpa only [one_smul] using h'

#print axioms actual_viterbo_euclidean_smooth_vector_field
#print axioms actual_viterbo_local_smooth_field_has_compact_complete_extension
end CannasHarness.Smooth.Ch11ViterboActualLocalLiouvilleCompleteFlow

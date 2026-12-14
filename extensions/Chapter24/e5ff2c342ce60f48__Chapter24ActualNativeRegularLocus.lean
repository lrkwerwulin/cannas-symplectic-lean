import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! An open regular locus for the actual manifold derivative into a
finite-dimensional real model, via continuous variation in native charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNativeRegularLocus

variable {E F M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A right inverse at one surjection cuts out an open neighborhood
of surjections: the composite on the target stays invertible. -/
theorem native_operator_surjective_isOpen :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  obtain ⟨r,hr⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let q : (E →L[ℝ] F) → (F →L[ℝ] F) := fun A ↦ A.comp r
  have hq : Continuous q :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (F := E) (G := F)).continuous_left
  have hrange : q L ∈ range ((↑) : (F ≃L[ℝ] F) → F →L[ℝ] F) :=
    ⟨ContinuousLinearEquiv.refl ℝ F,hr.symm⟩
  refine mem_of_superset ((ContinuousLinearEquiv.isOpen.preimage hq).mem_nhds hrange) ?_
  intro A
  rintro ⟨e,he⟩ y
  obtain ⟨v,hv⟩ := e.surjective y
  exact ⟨r v,(DFunLike.congr_fun he.symm v).trans hv⟩

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ F] in
/-- In every native chart the coordinate derivative is the actual
manifold derivative composed with the chart inverse derivative. -/
theorem native_regular_iff_coordinate (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    Surjective (mfderiv IE IF f x) ↔
      Surjective (fderiv ℝ (f ∘ (chartAt E p).symm) (chartAt E p x)) := by
  let e := chartAt E p
  have hY : e x ∈ e.target := e.map_source hx
  have hX : e.symm (e x) = x := e.left_inv hx
  have he : e.symm.MDifferentiable IE IE := (mdifferentiable_chart (I := IE) p).symm
  have hd := mfderiv_comp (I := IE) (I' := IE) (I'' := IF) (e x)
    (hf.mdifferentiableAt (by simp)) (he.mdifferentiableAt hY)
  rw [mfderiv_eq_fderiv,hX] at hd
  let de : E ≃L[ℝ] E := he.mfderiv hY
  have hde : Surjective (mfderiv IE IE e.symm (e x)) := de.surjective
  rw [hd]
  exact ⟨fun h ↦ h.comp hde,fun h y ↦ by
    obtain ⟨v,hv⟩ := h y
    exact ⟨(mfderiv IE IE e.symm (e x)) v,hv⟩⟩

/-- The full native regular set is open, not merely open in one
particular level or after removing unmatched ambient points. -/
theorem native_regular_locus_isOpen (f : M → F) (hf : ContMDiff IE IF ∞ f) :
    IsOpen {x : M | Surjective (mfderiv IE IF f x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := chartAt E p
  let h : E → F := f ∘ e.symm
  have he : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hH : ContDiffOn ℝ ∞ h e.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn he)
  have hC : ContinuousOn (fderiv ℝ h) e.target :=
    hH.continuousOn_fderiv_of_isOpen e.open_target (by simp)
  let S : Set (E →L[ℝ] F) := {L | Surjective L}
  let U := e.target ∩ (fderiv ℝ h) ⁻¹' S
  let V := e.source ∩ e ⁻¹' U
  have hU : IsOpen U := hC.isOpen_inter_preimage e.open_target native_operator_surjective_isOpen
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have hs : p ∈ e.source := mem_chart_source E p
  have hP : p ∈ V := ⟨hs,e.map_source hs,(native_regular_iff_coordinate f hf p p hs).mp hp⟩
  exact mem_of_superset (hV.mem_nhds hP) (fun y hy ↦
    (native_regular_iff_coordinate f hf p y hy.1).mpr hy.2.2)

#print axioms native_operator_surjective_isOpen
#print axioms native_regular_iff_coordinate
#print axioms native_regular_locus_isOpen
end CannasHarness.Smooth.Ch24ActualNativeRegularLocus

import CannasHarness.CodexAIGCChapter24NativeEquivariantChart
import CannasHarness.CodexAIGCChapter24NativeAmbientSliceProjection

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

abbrev momentCutKernel (μ : M → F) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O) :
    Submodule ℝ E :=
  ((momentLinear (E := E) μ p).prod P).ker

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem NativeFiniteEquivariantChart.inverse_derivative_at_zero
    (ψ : SmoothAction D G E M) (p : M) (C : NativeFiniteEquivariantChart ψ p) :
    HasMFDerivAt Iₑ Iₑ C.map.symm 0 (ContinuousLinearMap.id ℝ E) := by
  have hD : C.map.MDifferentiable Iₑ Iₑ :=
    ⟨C.smooth.mdifferentiableOn (by simp),C.smooth_inv.mdifferentiableOn (by simp)⟩
  have hT := C.map.map_source C.mem_source
  rw [C.at_center] at hT
  have hInv := hD.symm_comp_deriv C.mem_source
  rw [C.at_center,C.derivative.mfderiv] at hInv
  have hI : (mfderiv Iₑ Iₑ C.map.symm (0 : E) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun T : E →L[ℝ] E ↦ T v) hInv
  have h := (hD.mdifferentiableAt_symm hT).hasMFDerivAt
  exact (congrArg (fun T : E →L[ℝ] E ↦ HasMFDerivAt Iₑ Iₑ C.map.symm 0 T) hI).mp h

omit [FiniteDimensional ℝ D] in
/-- The two actual equations in the equivariant chart have precisely the
moment differential and the chosen transverse projection as derivative. -/
theorem nativeMomentCut_inChart_derivative
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (C : NativeFiniteEquivariantChart ψ p)
    {O : Submodule ℝ E} (P : E →L[ℝ] O) :
    HasFDerivAt (fun y : E ↦ (μ (C.map.symm y),P y))
      ((momentLinear (E := E) μ p).prod P) 0 := by
  let T := momentLinear (E := E) μ p
  let m := μ ∘ C.map.symm
  have hc0 : C.map.symm (0 : E) = p := C.at_center ▸ C.map.left_inv C.mem_source
  have hμD : HasMFDerivAt Iₑ 𝓘(ℝ,F) μ (C.map.symm (0 : E)) T := by
    rw [hc0]
    exact (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hmD' := (hμD.comp (0 : E) (C.inverse_derivative_at_zero ψ p)).hasFDerivAt
  have hmD : HasFDerivAt m T (0 : E) := by
    have hEq : T.comp (ContinuousLinearMap.id ℝ E) = T := ContinuousLinearMap.comp_id T
    exact (congrArg (fun A : E →L[ℝ] F ↦ HasFDerivAt m A (0 : E)) hEq).mp hmD'
  exact hmD.prodMk P.hasFDerivAt

omit [FiniteDimensional ℝ D] in
/-- Genuine ambient implicit slice coordinates: the first block is the
actual moment map and the orbit-coordinate constraint in the averaged
chart. The remaining block models the literal joint differential kernel. -/
theorem exists_nativeMomentCutChart
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) (hreg : Function.Surjective (momentLinear (E := E) μ p))
    (C : NativeFiniteEquivariantChart ψ p) (P : E →L[ℝ] (orbitLinear ψ p).range)
    (hP : ∀ o : (orbitLinear ψ p).range, P o.val = o) :
    let Z := (F × (orbitLinear ψ p).range) × momentCutKernel μ p P
    ∃ e : OpenPartialHomeomorph M Z,
      p ∈ e.source ∧ e.source ⊆ C.map.source ∧ e p = ((μ p,0),0) ∧
      (∀ x ∈ e.source, (e x).1 = (μ x,P (C.map x))) ∧
      ContMDiffOn Iₑ 𝓘(ℝ,Z) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ,Z) Iₑ ∞ e.symm e.target := by
  dsimp only
  let O := (orbitLinear ψ p).range
  let V := F × O
  let T := momentLinear (E := E) μ p
  let L : E →L[ℝ] V := T.prod P
  let K := momentCutKernel μ p P
  let Z := V × K
  have hO := orbitRange_le_momentKernel ψ η μ hμ p
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := hreg y.1
    let z : O := y.2 - P x
    refine ⟨x+z.val,Prod.ext ?_ ?_⟩
    · change T (x+z.val) = y.1
      have hZ : T z.val = 0 := hO z.property
      rw [map_add,hZ,add_zero]
      exact hx
    · change P (x+z.val) = y.2
      rw [map_add,hP z]
      change P x + (y.2 - P x) = y.2
      abel
  obtain ⟨B,hB⟩ := K.exists_isCompl
  let R : E →L[ℝ] K := (K.projectionOnto B hB).toContinuousLinearMap
  have hRker : R.toLinearMap.ker = B := Submodule.ker_projectionOnto hB
  have hRrange : R.toLinearMap.range = ⊤ := LinearMap.range_eq_of_proj
    (fun v ↦ Submodule.projectionOnto_apply_left hB v)
  have hLR : IsCompl L.toLinearMap.ker R.toLinearMap.ker := by
    rw [hRker]
    exact hB
  let Q₀ : E ≃ₗ[ℝ] Z := LinearMap.equivProdOfSurjectiveOfIsCompl L.toLinearMap R.toLinearMap
    (LinearMap.range_eq_top.mpr (show Function.Surjective L.toLinearMap from hL)) hRrange hLR
  let Q : E ≃L[ℝ] Z := Q₀.toContinuousLinearEquiv
  let c := C.map
  let m := μ ∘ c.symm
  let k : E → Z := fun y ↦ ((m y,P y),R y)
  have hT : (0 : E) ∈ c.target := C.at_center ▸ c.map_source C.mem_source
  have hc0 : c.symm (0 : E) = p := C.at_center ▸ c.left_inv C.mem_source
  have hm : ContDiffOn ℝ ∞ m c.target :=
    (hμ.smooth.comp_contMDiffOn C.smooth_inv).contDiffOn
  have hk : ContDiffOn ℝ ∞ k c.target :=
    (hm.prodMk P.contDiff.contDiffOn).prodMk R.contDiff.contDiffOn
  have hkD : HasFDerivAt k (Q : E →L[ℝ] Z) (0 : E) :=
    (nativeMomentCut_inChart_derivative ψ η μ hμ p C P).prodMk R.hasFDerivAt
  obtain ⟨d,hd,_,he,hds,hdi⟩ := squareSmoothPatch_of_equiv_derivative k Q 0
    c.target c.open_target hT hk hkD
  let e := c.trans d
  have hp : p ∈ e.source := by
    refine ⟨C.mem_source,?_⟩
    change C.map p ∈ d.source
    rw [C.at_center]
    exact hd
  refine ⟨e,hp,inter_subset_left,?_,?_,?_,?_⟩
  · change d (c p) = _
    rw [C.at_center,he]
    change ((μ (c.symm 0),P 0),R 0) = _
    rw [hc0,map_zero,map_zero]
  · intro x hx
    change (d (c x)).1 = _
    rw [he]
    change (μ (c.symm (c x)),P (c x)) = _
    rw [c.left_inv hx.1]
  · exact hds.contMDiffOn.comp (C.smooth.mono inter_subset_left) inter_subset_right
  · exact C.smooth_inv.comp (hdi.contMDiffOn.mono inter_subset_left) inter_subset_right

end CannasHarness.Smooth.Ch24FiniteSlice

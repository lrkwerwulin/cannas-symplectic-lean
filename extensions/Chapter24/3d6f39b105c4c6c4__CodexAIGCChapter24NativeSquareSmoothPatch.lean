import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine square inverse-function chart with smooth inverse throughout
a smaller open target. The extra shrink to the open invertible-derivative
locus is what makes this a statement on the patch, not just its center. -/
theorem squareSmoothPatch_of_equiv_derivative (k : E → F) (c : E ≃L[ℝ] F)
    (u : E) (s : Set E) (hs : IsOpen s) (hu : u ∈ s) (hk : ContDiffOn ℝ ∞ k s)
    (hd : HasFDerivAt k (c : E →L[ℝ] F) u) :
    ∃ e : OpenPartialHomeomorph E F, u ∈ e.source ∧ e.source ⊆ s ∧
      (e : E → F) = k ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hAt : ContDiffAt ℝ ∞ k u := (hk u hu).contDiffAt (hs.mem_nhds hu)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let d := hAt.toOpenPartialHomeomorph k hd hn
  have hdU : u ∈ d.source := hAt.mem_toOpenPartialHomeomorph_source hd hn
  have hdk : (d : E → F) = k := rfl
  let OK := range (fun A : E ≃L[ℝ] F ↦ (A : E →L[ℝ] F))
  have hOK : IsOpen OK := ContinuousLinearEquiv.isOpen
  have hDC : ContinuousOn (fderiv ℝ k) s := by
    intro x hx
    have hc := ((hk x hx).contDiffAt (hs.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
    exact hc.continuousAt.continuousWithinAt
  let W := s ∩ (fderiv ℝ k) ⁻¹' OK
  have hW : IsOpen W := hDC.isOpen_inter_preimage hs hOK
  have huW : u ∈ W := ⟨hu,c,hd.fderiv.symm⟩
  let e := d.restrOpen W hW
  have hsub : e.source ⊆ s := fun _ h ↦ h.2.1
  refine ⟨e,⟨hdU,huW⟩,hsub,hdk,hk.mono hsub,?_⟩
  intro y hy
  have hys := e.map_target hy
  have hys' : e.symm y ∈ s := hsub hys
  obtain ⟨A,hA⟩ := hys.2.2
  have hAt' := (hk _ hys').contDiffAt (hs.mem_nhds hys')
  have hd' : HasFDerivAt e (A : E →L[ℝ] F) (e.symm y) := by
    change (A : E →L[ℝ] F) = fderiv ℝ k (e.symm y) at hA
    change HasFDerivAt k (A : E →L[ℝ] F) (e.symm y)
    rw [hA]
    exact (hAt'.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hy hd' hAt').contDiffWithinAt

end CannasHarness.Smooth.Ch24FiniteSlice

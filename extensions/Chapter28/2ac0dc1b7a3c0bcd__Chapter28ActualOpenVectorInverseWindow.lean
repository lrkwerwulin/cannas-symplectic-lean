import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOpenVectorInverseWindow
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine TWO-SIDED smooth local inverse on an actual open
window contained in the domain on which the original function is
smooth. Pointwise formal C∞ at the basepoint alone is not used
to infer uniform C∞ around it. The invertible derivative locus
is genuinely open in the given smooth domain. -/
theorem exists_actualOpenVectorPartialDiffeomorph
    (f : E→F) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x∈U) (L : E≃L[ℝ]F) (hL : HasFDerivAt f (L : E→L[ℝ]F) x) :
    ∃ C : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞,
      x∈C.source ∧ C.source⊆U ∧ EqOn f C C.source := by
  let P : Set (E→L[ℝ]F) := range ((↑) : (E≃L[ℝ]F)→E→L[ℝ]F)
  let S := U ∩ (fderiv ℝ f) ⁻¹' P
  have hS : IsOpen S := 
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hxS : x∈S := ⟨hx,⟨L,hL.fderiv.symm⟩⟩
  let hAt := hf.contDiffAt (hU.mem_nhds hx)
  let H₀ := hAt.toOpenPartialHomeomorph f hL (by simp : (∞:ℕ∞ω)≠0)
  let H := H₀.restr S
  have hSource : H.source=H₀.source∩S := H₀.restr_source' S hS
  have hSmall : H.source⊆S := fun y hy=> (hSource ▸ hy).2
  have hxH : x∈H.source := hSource.symm ▸ ⟨hAt.mem_toOpenPartialHomeomorph_source hL (by simp),hxS⟩
  have hOfFun : (H:E→F)=f := rfl
  have hForward : ContDiffOn ℝ ∞ (H:E→F) H.source := by
    rw [hOfFun]
    exact hf.mono (hSmall.trans inter_subset_left)
  have hBackward : ContDiffOn ℝ ∞ H.symm H.target := by
    intro y hy
    have hyS := hSmall (H.map_target hy)
    obtain ⟨A,hA⟩ := hyS.2
    have hF : ContDiffAt ℝ ∞ f (H.symm y) := hf.contDiffAt (hU.mem_nhds hyS.1)
    have hD0 : DifferentiableAt ℝ f (H.symm y) := hF.differentiableAt (by simp)
    have hd : HasFDerivAt f (A : E→L[ℝ]F) (H.symm y) :=
      hA.symm ▸ hD0.hasFDerivAt
    have hdH : HasFDerivAt (H:E→F) (A : E→L[ℝ]F) (H.symm y) := by
      rw [hOfFun]
      exact hd
    have hFH : ContDiffAt ℝ ∞ (H:E→F) (H.symm y) := by
      rw [hOfFun]
      exact hF
    exact (H.contDiffAt_symm hy hdH hFH).contDiffWithinAt
  let C : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ :=
    ⟨H.toPartialEquiv,H.open_source,H.open_target,hForward.contMDiffOn,hBackward.contMDiffOn⟩
  exact ⟨C,hxH,hSmall.trans inter_subset_left,fun _ _↦rfl⟩

end CannasHarness.Chapter28ActualOpenVectorInverseWindow

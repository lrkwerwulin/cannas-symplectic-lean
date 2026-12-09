import CannasHarness.CodexAIGCChapter20StabilityDiffeomorphism
import CannasHarness.CodexAIGCUnnumbered20LegendreDualValue

/-! # Derivative of the Legendre dual
Cannas da Silva §20.2, Theorem 20.9, PDF 130:b010, printed p. 122. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem dual_hasFDerivAt_using_inverse
    (F : V → ℝ) (hF : HessianPositive F)
    (e : OpenPartialHomeomorph V (V →L[ℝ] ℝ))
    (ht : e.target = stabilitySet F) (hm : ∀ p, e p = transform F p)
    (hS : ContDiffOn ℝ ∞ e.symm e.target)
    (ell : V →L[ℝ] ℝ) (hell : ell ∈ e.target) :
    HasFDerivAt (dualFunction F) (ContinuousLinearMap.apply ℝ ℝ (e.symm ell)) ell := by
  let G : (V →L[ℝ] ℝ) → V := e.symm
  have hG : DifferentiableAt ℝ G ell :=
    ((hS ell hell).contDiffAt (e.open_target.mem_nhds hell)).differentiableAt (by simp)
  have hFe : fderiv ℝ F (G ell) = ell := by
    change transform F (e.symm ell) = ell
    rw [← hm]
    exact e.right_inv hell
  have hA := (hasFDerivAt_id ell).clm_apply hG.hasFDerivAt
  have hB := (hF.1.differentiable (by simp) (G ell)).hasFDerivAt.comp ell hG.hasFDerivAt
  have hAB := hA.sub hB
  rw [hFe] at hAB
  have hd : ell.comp (fderiv ℝ G ell) +
      (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).flip (G ell) -
      ell.comp (fderiv ℝ G ell) = ContinuousLinearMap.apply ℝ ℝ (G ell) := by
    ext k
    change ell ((fderiv ℝ G ell) k) + k (G ell) - ell ((fderiv ℝ G ell) k) = k (G ell)
    ring
  simp only [id_eq] at hAB
  rw [hd] at hAB
  apply hAB.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hell] with k hk
  have hv := dualFunction_eq_at_transformInverse F e ht hm k (ht ▸ hk)
  exact hv

/-- The exact existing statement of Theorem 20.9, with the usual
double-dual evaluation map, is now proved. -/
theorem inverseIsDualTransform (F : V → ℝ) : inverseIsDualTransformStatement F := by
  intro hF p
  obtain ⟨e, hs, ht, hm, _, hi⟩ := transformDiffeomorphism F hF
  have hp : p ∈ e.source := hs.symm ▸ mem_univ _
  have htarget : transform F p ∈ e.target := hm p ▸ e.map_source hp
  refine ⟨ht ▸ htarget, ?_⟩
  have h := dual_hasFDerivAt_using_inverse F hF e ht hm hi _ htarget
  have hS : stabilitySet F ∈ nhds (transform F p) := ht ▸ e.open_target.mem_nhds htarget
  rw [fderivWithin_of_mem_nhds hS, h.fderiv, ← hm p, e.left_inv hp]

#print axioms inverseIsDualTransform
end CannasHarness.Legendre.Ch20

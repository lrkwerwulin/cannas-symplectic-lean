import CannasHarness.CodexAIGCChapter20StabilityImage
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # The Legendre map is a diffeomorphism onto its stability set
Cannas da Silva §20.2, Proposition 20.7, PDF 130:b006 (printed p. 122).
This proves the pre-existing statement on its exact possibly proper target. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def derivativeEquiv (F : V → ℝ) (hF : HessianPositive F) (p : V) :
    V ≃L[ℝ] (V →L[ℝ] ℝ) := by
  let A := fderiv ℝ (transform F) p
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hp := hF.2 p v hn
    change 0 < A v v at hp
    change A v = 0 at hv
    simp [hv] at hp
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans
      (show Module.Dual ℝ V ≃ₗ[ℝ] (V →L[ℝ] ℝ) from LinearMap.toContinuousLinearMap).finrank_eq
  exact (A.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv

/-- The genuine Legendre derivative is open, by the strict inverse
function theorem and invertibility of the positive Hessian. -/
theorem transform_isOpenMap (F : V → ℝ) (hF : HessianPositive F) :
    IsOpenMap (transform F) := by
  apply isOpenMap_of_hasStrictFDerivAt_equiv (f' := derivativeEquiv F hF)
  intro p
  have hs := (transform_contDiff F hF).contDiffAt (x := p)
  have hd : HasFDerivAt (transform F) (derivativeEquiv F hF p : V →L[ℝ] (V →L[ℝ] ℝ)) p :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  exact hs.hasStrictFDerivAt' hd (by simp)

/-- The stability set is actually open, with no full-surjectivity assumption. -/
theorem stabilitySet_isOpen (F : V → ℝ) (hF : HessianPositive F) :
    IsOpen (stabilitySet F) := by
  rw [← range_transform_eq_stabilitySet F hF]
  exact (transform_isOpenMap F hF).isOpen_range

/-- Exact proof of the book's previously stated Proposition 20.7. -/
theorem transformDiffeomorphism (F : V → ℝ) : transformDiffeomorphismStatement F := by
  intro hF
  have hs := transform_contDiff F hF
  have hi := transform_injective F hF
  have ho := transform_isOpenMap F hF
  let hEmb : IsOpenEmbedding (transform F) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous hi ho
  let e := hEmb.toOpenPartialHomeomorph (transform F)
  have hsource : e.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source ..
  have htarget : e.target = stabilitySet F :=
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target ..).trans
      (range_transform_eq_stabilitySet F hF)
  have hmap : (e : V → V →L[ℝ] ℝ) = transform F :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply ..
  refine ⟨e, hsource, htarget, congrFun hmap, ?_, ?_⟩
  · rw [hmap]
    exact hs.contDiffOn
  · intro ell hell
    let p := e.symm ell
    have hp : transform F p = ell := by
      rw [← hmap]
      exact e.right_inv hell
    have hsp := hs.contDiffAt (x := p)
    have hd : HasFDerivAt (transform F) (derivativeEquiv F hF p : V →L[ℝ] (V →L[ℝ] ℝ)) p :=
      (hsp.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let lh := hsp.toOpenPartialHomeomorph (transform F) hd hn
    have hmem : ell ∈ lh.target := hp ▸ hsp.image_mem_toOpenPartialHomeomorph_target hd hn
    have hl := hsp.to_localInverse hd hn
    rw [hp] at hl
    apply ContDiffAt.contDiffWithinAt
    apply hl.congr_of_eventuallyEq
    filter_upwards [lh.open_target.mem_nhds hmem, e.open_target.mem_nhds hell] with q hq hqe
    apply hi
    change transform F (e.symm q) = transform F (lh.symm q)
    rw [← hmap] at *
    exact (e.right_inv hqe).trans (lh.right_inv hq).symm

#print axioms transform_isOpenMap
#print axioms stabilitySet_isOpen
#print axioms transformDiffeomorphism
end CannasHarness.Legendre.Ch20

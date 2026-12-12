import CannasHarness.Chapter07ActualParametricScalarPrimitive

/-! The exact previously verified radial primitive gives a smooth
global Euclidean potential for the symmetric Fréchet covector used
to globalize a collar height. This neither introduces a new Poincaré
axiom nor assumes simple connectivity of a collar complement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 310000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualEuclideanCollarPrimitive
open CannasHarness.Chapter07ActualParametricScalarPrimitive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_global_smooth_primitive_for_symmetric_covector
    (A : E→E→L[ℝ]ℝ) (hA : ContDiff ℝ ∞ A)
    (hSym : ∀x u v : E,fderiv ℝ A x u v=fderiv ℝ A x v u) :
    ∃ f : E→ℝ,ContDiff ℝ ∞ f ∧ ∀x,HasFDerivAt f (A x) x := by
  let B : ℝ×E→E→L[ℝ]ℝ := fun z=>A z.2
  let Z : Set ℝ := univ
  let U : Set E := univ
  let F := parametricRadialScalar B (0:E)
  have hB : ContDiffOn ℝ ∞ B (Z×ˢU) := (hA.comp contDiff_snd).contDiffOn
  have hF0 := parametricRadialScalar_smooth B Z isClosed_univ convex_univ
    (by simp [Z]) U isClosed_univ convex_univ (by simp [U]) 0 (mem_univ _) hB
  have hF : ContDiff ℝ ∞ F := by
    change ContDiffOn ℝ ∞ F ((univ:Set ℝ)×ˢ(univ:Set E)) at hF0
    simpa only [univ_prod_univ,contDiffOn_univ] using hF0
  let f : E→ℝ := fun x=>F (0,x)
  refine ⟨f,hF.comp (contDiff_const.prodMk contDiff_id),?_⟩
  intro x
  have hBD : ∀ t∈Z,∀y∈U,∀u v : E,
      fderivWithin ℝ (fun z=>B (t,z)) U y u v=fderivWithin ℝ (fun z=>B (t,z)) U y v u := by
    intro t _ y _ u v
    change fderivWithin ℝ A univ y u v=fderivWithin ℝ A univ y v u
    rw [fderivWithin_univ]
    exact hSym y u v
  have he := parametricRadialScalar_hasFDerivWithinAt B U convex_univ 0
    (mem_univ _) hB hBD 0 (mem_univ _) x (mem_univ _)
  exact he.hasFDerivAt (by simp [U])

#print axioms actual_viterbo_global_smooth_primitive_for_symmetric_covector
end CannasHarness.Smooth.Ch11ViterboActualEuclideanCollarPrimitive


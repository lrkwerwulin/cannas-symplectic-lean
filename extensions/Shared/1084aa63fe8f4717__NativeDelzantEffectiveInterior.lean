import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cannas da Silva, January 2006, §28.2 and §29.2–§29.4.
A vertex and its actual integral edge directions give a point with strictly
positive slack in every primitive facet. Any genuine ambient moment lift of
this point has trivial coordinatewise circle stabilizer. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NativeDelzantEffectiveInterior

private def rowEval {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ j, x j * a j
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private abbrev castRow {n : ℕ} (a : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ (a j : ℝ)

private theorem intBasis_row_not_all_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (a : Fin n → ℤ) (ha : a ≠ 0) :
    ∃ j, rowEval (castRow a) (castRow (b j)) ≠ 0 := by
  by_contra! hn
  have hL : rowEval a = 0 := by
    apply b.ext
    intro j
    change (∑ k, b j k * a k) = 0
    have h := hn j
    change (∑ k, (b j k : ℝ) * (a k : ℝ)) = 0 at h
    exact_mod_cast h
  apply ha
  funext j
  have h := LinearMap.congr_fun hL (Pi.basisFun ℤ (Fin n) j)
  simpa [rowEval, Pi.basisFun_apply, Pi.single_apply] using h

/-- The average of the vertex and one positive step on each of its actual
integral-basis edge rays has strict slack for every nonzero defining row.
No full-dimensionality or interior assumption is added. -/
theorem exists_strict_slack_at_basis_vertex {n d : ℕ}
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (t : Fin n → ℝ) (ht : ∀ j, 0 < t j)
    (hp : ∀ i, (∑ j, p j * (v i j : ℝ)) ≤ bounds i)
    (he : ∀ j i, (∑ k, (p + t j • castRow (b j)) k * (v i k : ℝ)) ≤ bounds i)
    (hn : ∀ i, v i ≠ 0) :
    ∃ q : Fin n → ℝ, ∀ i, (∑ j, q j * (v i j : ℝ)) < bounds i := by
  let edge (j : Fin n) := p + t j • castRow (b j)
  let w : ℝ := (n : ℝ) + 1
  have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨w⁻¹ • (p + ∑ j, edge j), ?_⟩
  intro i
  let L := rowEval (castRow (v i))
  change L (w⁻¹ • (p + ∑ j, edge j)) < bounds i
  rw [map_smul, smul_eq_mul, map_add, map_sum, inv_mul_lt_iff₀ hw]
  have hp' : L p ≤ bounds i := hp i
  have hi (j : Fin n) : L (edge j) ≤ bounds i := he j i
  have hconst : w * bounds i = bounds i + ∑ _j : Fin n, bounds i := by
    simp [w, add_mul, add_comm]
  rw [hconst]
  by_cases h : L p < bounds i
  · exact add_lt_add_of_lt_of_le h (Finset.sum_le_sum (fun j _ ↦ hi j))
  · have hp'' : L p = bounds i := le_antisymm hp' (le_of_not_gt h)
    obtain ⟨j, hj⟩ := intBasis_row_not_all_zero b (v i) (hn i)
    have hj' : L (edge j) < bounds i := by
      apply lt_of_le_of_ne (hi j)
      intro heq
      have hmap : L (edge j) = L p + t j * L (castRow (b j)) := by
        simp [edge, smul_eq_mul]
      rw [hmap, hp''] at heq
      have hz : t j * L (castRow (b j)) = 0 := by linarith
      exact (mul_ne_zero (ht j).ne' hj) hz
    rw [hp'']
    exact add_lt_add_of_le_of_lt (le_refl _) (Finset.sum_lt_sum (fun k _ ↦ hi k)
      ⟨j, Finset.mem_univ j, hj'⟩)

/-- The exact primitive-normal hypothesis of the finite facet presentation
implies existence of a point with all slacks strictly positive. -/
theorem exists_strict_slack_of_primitive_vertex {n d : ℕ}
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (t : Fin n → ℝ) (ht : ∀ j, 0 < t j)
    (hp : ∀ i, (∑ j, p j * (v i j : ℝ)) ≤ bounds i)
    (he : ∀ j i, (∑ k, (p + t j • castRow (b j)) k * (v i k : ℝ)) ≤ bounds i)
    (hprimitive : ∀ i (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1) :
    ∃ q : Fin n → ℝ, ∀ i, (∑ j, q j * (v i j : ℝ)) < bounds i := by
  apply exists_strict_slack_at_basis_vertex v bounds p b t ht hp he
  intro i hi
  have h := hprimitive i 0 ⟨0, by simp [hi]⟩
  omega

/-- With the book's exact period-one factor and sign, a strict feasible
moment value forces every complex coordinate of every lift to be nonzero. -/
theorem lift_no_zero_coordinate {d : ℕ}
    (bounds y : Fin d → ℝ) (z : Fin d → ℂ)
    (hy : ∀ i, y i < bounds i)
    (hμ : ∀ i, bounds i - Real.pi * ‖z i‖ ^ 2 = y i) :
    ∀ i, z i ≠ 0 := by
  intro i hz
  have he := hμ i
  simp [hz] at he
  exact (hy i).ne he.symm

/-- The actual diagonal circle action at such a lift detects equality of
any two acting torus elements, not merely infinitesimal vectors. -/
theorem diagonal_action_injective_at_nonzero {d : ℕ}
    (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) :
    Function.Injective (fun (a : Fin d → Circle) i ↦ (a i : ℂ) * z i) := by
  intro a a' h
  funext i
  apply Subtype.ext
  exact mul_right_cancel₀ (hz i) (congrFun h i)

/-- Equality modulo a genuine kernel action can only fix the residual
orbit representative when the residual torus element is the identity. -/
theorem projected_identity_of_lift_orbit_eq {d : ℕ} {G : Type*} [One G]
    (projection : (Fin d → Circle) → G) (bounds y : Fin d → ℝ)
    (z : Fin d → ℂ) (hy : ∀ i, y i < bounds i)
    (hμ : ∀ i, bounds i - Real.pi * ‖z i‖ ^ 2 = y i)
    {a k : Fin d → Circle} (hk : projection k = 1)
    (h : (fun i ↦ (a i : ℂ) * z i) = fun i ↦ (k i : ℂ) * z i) :
    projection a = 1 := by
  have ha := diagonal_action_injective_at_nonzero z
    (lift_no_zero_coordinate bounds y z hy hμ) h
  exact (congrArg projection ha).trans hk

end NativeDelzantEffectiveInterior

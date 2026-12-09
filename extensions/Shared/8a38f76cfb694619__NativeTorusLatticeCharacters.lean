import CannasHarness.NativeFixedPointCharacters
import CannasHarness.NativeRealPeriodicCharacter
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
open scoped BigOperators Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

/-- The additive torus point given by real coordinates modulo one. -/
def realUnitTorus {n : ℕ} (r : Fin n → ℝ) : UnitTorus n :=
  fun j => (r j : AddCircle (1 : ℝ))

private def torusCoordinate {n : ℕ} (j : Fin n) (u : ℝ) : UnitTorus n :=
  fun i => if i = j then (u : AddCircle (1 : ℝ)) else 0

private theorem torusCoordinate_continuous {n : ℕ} (j : Fin n) :
    Continuous (torusCoordinate j) := by
  apply continuous_pi
  intro i
  by_cases hk : i = j
  · simp only [torusCoordinate, if_pos hk]
    exact (show Continuous (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) from AddCircle.continuous_mk' (1 : ℝ))
  · simpa only [torusCoordinate, if_neg hk] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : AddCircle (1 : ℝ))))

/-- A continuous multiplicative character of the unit torus has integral
weights in its canonical period-one coordinates. -/
theorem unitTorus_character_integerWeights {n : ℕ}
    (χ : Multiplicative (UnitTorus n) → ℂ) (hc : Continuous χ) (h1 : χ 1 = 1)
    (hm : ∀ a b, χ (a*b) = χ a * χ b) :
    ∃ w : Fin n → ℤ, ∀ r : Fin n → ℝ,
      χ (Multiplicative.ofAdd (realUnitTorus r)) =
        Complex.exp (∑ j, (r j : ℂ) * (w j : ℂ) * (2 * Real.pi * Complex.I)) := by
  let ξ : UnitTorus n → ℂ := fun t => χ (Multiplicative.ofAdd t)
  have hx0 : ξ 0 = 1 := h1
  have hxa (a b : UnitTorus n) : ξ (a+b) = ξ a * ξ b := hm _ _
  have hxc : Continuous ξ := hc.comp
    (show Continuous (Multiplicative.ofAdd : UnitTorus n → Multiplicative (UnitTorus n)) from continuous_id)
  have hloc (j : Fin n) : ∃ k : ℤ, ∀ u : ℝ, ξ (torusCoordinate j u) =
      Complex.exp ((u : ℂ) * (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    refine continuous_periodOneCharacter_integerWeight _
      (hxc.comp (torusCoordinate_continuous j)) ?_ ?_ ?_
    · have hz : torusCoordinate j 0 = 0 := by
        funext i
        by_cases hi : i = j <;> simp [torusCoordinate, hi]
      simp only [hz, hx0]
    · have hz : torusCoordinate j 1 = 0 := by
        funext i
        by_cases hi : i = j <;> simp [torusCoordinate, hi, AddCircle.coe_period]
      simp only [hz, hx0]
    · intro u v
      have hcv : torusCoordinate j (u+v) = torusCoordinate j u + torusCoordinate j v := by
        funext i
        by_cases hi : i = j <;> simp [torusCoordinate, hi]
      rw [hcv, hxa]
  choose w hw using hloc
  refine ⟨w, ?_⟩
  intro r
  have hsplit : realUnitTorus r = ∑ j, torusCoordinate j (r j) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [realUnitTorus, torusCoordinate]
    · intro j _ hj
      simp [torusCoordinate, Ne.symm hj]
    · simp
  have hsum (s : Finset (Fin n)) :
      ξ (∑ j ∈ s, torusCoordinate j (r j)) = ∏ j ∈ s, ξ (torusCoordinate j (r j)) := by
    induction s using Finset.induction_on with
    | empty => simp [hx0]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, hxa, ih]
  change ξ (realUnitTorus r) = _
  rw [hsplit, hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl (fun j _ => hw j (r j))

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- Each nonzero joint-eigenvector label of the actual fixed tangent action
is given by an integral row in canonical coordinates, and the actual
joint eigenspaces span. -/
theorem torusFixedPointRepresentation_integerWeights
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E),
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, Module.End.eigenspace (R t) (χ t)) = ⊤ ∧
        ∀ (v : E) (_ : v ≠ 0) (χ : Multiplicative (UnitTorus n) → ℂ),
          (∀ t, R t v = χ t • v) →
          ∃ k : Fin n → ℤ, ∀ r : Fin n → ℝ,
            χ (Multiplicative.ofAdd (realUnitTorus r)) =
              Complex.exp (∑ j, (r j : ℂ) * (k j : ℂ) * (2 * Real.pi * Complex.I)) := by
  obtain ⟨K,hK,R,hR,hs,hchar⟩ := torusFixedPointRepresentation_unitaryCharacters x hx h w hw
  refine ⟨K,hK,R,hR,hs,?_⟩
  intro v hv χ he
  obtain ⟨h1,hm,_,hc⟩ := hchar v hv χ he
  exact unitTorus_character_integerWeights χ hc h1 hm
end Native
end CannasHarness.NativeDelzant

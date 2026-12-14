import CannasHarness.Chapter24WeightedFiniteCoordinateChart
import Mathlib.Data.Fin.VecNotation

/-! Literal three-coordinate check: original weights (3,5,7), first coordinate equal to 1,
and the actual remaining coordinates modulo cube roots with transverse weights 5 and 7. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
namespace CannasHarness.Chapter24WeightedFiniteCoordinateChart.Raw
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization

abbrev w : Fin 3 → ℕ := ![3,5,7]

abbrev RawTransverse := {j : Fin 3 // j ≠ 0} → ℂ

abbrev RawResidualQuotient :=
  Quotient (@MulAction.orbitRel (rootsOfUnity 3 ℂ) RawTransverse _ (residualAction w 0))

abbrev RawActualPatch := {q : ComplexProjectiveQuotient w //
  ∃ z : NonzeroVector 3, z.val 0 ≠ 0 ∧ complexQuotientMk w z = q}

theorem raw_actual_patch_open :
    IsOpen {q : ComplexProjectiveQuotient w |
      ∃ z : NonzeroVector 3, z.val 0 ≠ 0 ∧ complexQuotientMk w z = q} :=
  coordinatePatch_isOpen w 0

def raw_actual_chart : RawResidualQuotient ≃ₜ RawActualPatch :=
  weightedCoordinateChart w 0 (by decide)

theorem raw_native_representative (v : RawTransverse) :
    (raw_actual_chart (residualMk w 0 v)).val =
      complexQuotientMk w
        (⟨![1,v ⟨1,by decide⟩,v ⟨2,by decide⟩],by
          intro h
          have hz := congrFun h (0 : Fin 3)
          simp at hz⟩ : NonzeroVector 3) := by
  change complexQuotientMk w (sliceVector 0 v) = _
  apply congrArg (complexQuotientMk w)
  apply Subtype.ext
  funext j
  cases j using Fin.cases with
  | zero => exact sliceVector_pivot 0 v
  | succ j =>
    cases j using Fin.cases with
    | zero => exact sliceVector_transverse 0 v 1 (by decide)
    | succ j =>
      have h : j = 0 := Fin.eq_zero j
      rw [h]
      exact sliceVector_transverse 0 v 2 (by decide)

theorem raw_native_residual_weights (g : rootsOfUnity 3 ℂ) (v : RawTransverse) :
    residualScale w 0 g v ⟨1,by decide⟩ = ((g.val : ℂˣ) : ℂ) ^ (5 : ℕ) * v ⟨1,by decide⟩ ∧
    residualScale w 0 g v ⟨2,by decide⟩ = ((g.val : ℂˣ) : ℂ) ^ (7 : ℕ) * v ⟨2,by decide⟩ :=
  ⟨rfl,rfl⟩

/-- The center -1 lies on the principal branch cut; the centered branch really
is continuous there, and its cubing law holds on all nonzero inputs. -/
theorem raw_negative_center_branch :
    ∃ f : ℂ → ℂ, ContinuousAt f (-1) ∧ ∀ z : ℂ, z ≠ 0 → (f z)^3 = z := by
  refine ⟨centeredRoot 3 (-1), centeredRoot_continuousAt 3 (by norm_num), ?_⟩
  intro z hz
  exact centeredRoot_pow 3 (by decide) (by norm_num) hz

#print axioms raw_actual_patch_open
#print axioms raw_actual_chart
#print axioms raw_native_representative
#print axioms raw_native_residual_weights
#print axioms raw_negative_center_branch
end CannasHarness.Chapter24WeightedFiniteCoordinateChart.Raw

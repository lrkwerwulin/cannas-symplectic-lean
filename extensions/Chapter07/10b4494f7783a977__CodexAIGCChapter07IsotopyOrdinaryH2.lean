import CannasHarness.CodexAIGCChapter07StrongIsotopy
import CannasHarness.CodexAIGCChapter07OrdinaryH2Core

/-! Cannas §7.1, printed p.42/PDF p.50:b009. Equality of actual ordinary
degree-two quotient classes, not a proxy equivalence or endpoint assertion. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch07Isotopy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuine smooth primitive puts the difference of the actual
global cocycles into the ordinary boundary submodule. -/
theorem ordinaryH2Class_eq_of_exact (w w' : SymplecticForm E M)
    {β : Form E M 1} (hβ : β.IsSmooth)
    (hd : β.exteriorDerivative = w.form - w'.form) :
    w.ordinaryH2Class = w'.ordinaryH2Class := by
  unfold SymplecticForm.ordinaryH2Class deRhamClass
  apply (Submodule.Quotient.eq _).mpr
  change w.form - w'.form ∈ deRhamBoundaries E M (Set.univ : Set M) 2
  apply Submodule.subset_span
  refine ⟨β, fun p ↦ (hβ p).mono inter_subset_left, ?_⟩
  intro p _
  exact (congrFun hd p).symm

def reversedIsotopySymplecticForm (ρ : Isotopy E M) (w : SymplecticForm E M) (t : ℝ) :
    SymplecticForm E M := ⟨reversedIsotopyPullback ρ w.form t, reversedIsotopyPullback_isSymplectic ρ w t⟩

/-- The class of the actual path is independent of time in the installed
ordinary global de Rham quotient. -/
theorem reversedIsotopyPullback_ordinaryH2Class (ρ : Isotopy E M) (w : SymplecticForm E M) (t : ℝ) :
    (reversedIsotopySymplecticForm ρ w t).ordinaryH2Class =
      (reversedIsotopySymplecticForm ρ w 0).ordinaryH2Class := by
  obtain ⟨β,hβ,hd⟩ := reversedIsotopyPullback_exact_intrinsic ρ w t
  exact ordinaryH2Class_eq_of_exact _ _ hβ hd

private theorem symplecticForm_eq_of_form_eq (w w' : SymplecticForm E M)
    (h : w.form = w'.form) : w = w' := by
  cases w
  cases w'
  cases h
  rfl

/-- In the original endpoint convention each form on the path has
the actual class of the first endpoint (and hence also of the second). -/
theorem strongIsotopy_path_ordinaryH2Class (ρ : Isotopy E M) (w₀ w₁ : SymplecticForm E M)
    (h : IsSymplectomorphism w₀ w₁ (ρ.atTime 1)) (t : ℝ) :
    (reversedIsotopySymplecticForm ρ w₁ t).ordinaryH2Class = w₀.ordinaryH2Class := by
  have hw : reversedIsotopySymplecticForm ρ w₁ 0 = w₀ :=
    symplecticForm_eq_of_form_eq _ _ (reversedIsotopyPullback_zero ρ w₀ w₁ h)
  exact (reversedIsotopyPullback_ordinaryH2Class ρ w₁ t).trans
    (congrArg SymplecticForm.ordinaryH2Class hw)

end CannasHarness.Smooth.Ch07Isotopy

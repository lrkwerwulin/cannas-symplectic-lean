import CannasHarness.Chapter30ActualCoisotropicHaarCross
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Pointwise compact-group-equivariant coisotropic extension in
the actual two real ambient spaces. No initial full or mixed
comparison is assumed. This is first-order data, not an extension
over a submanifold nor a geometric neighborhood comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

noncomputable section
open Set Function MeasureTheory TopologicalSpace
namespace CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension
variable {H V₀ V₁ W : Type*}
  [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Whole-group Haar normalized on its actual compact top set. -/
def actualCoisotropicUnitHaar (H : Type*) [Group H] [TopologicalSpace H] [T2Space H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    Measure H :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩, by simp⟩ : PositiveCompacts H)

theorem actual_coisotropicUnitHaar_univ :
    actualCoisotropicUnitHaar H (univ : Set H) = 1 :=
  Measure.haarMeasure_self

/-- An actual continuous-linear symplectic comparison extending the
marked injections and intertwining the literal compact group.
Neither ordinary symplectic extension nor an equivariant splitting
is supplied. A compact Lie stabilizer meets the group hypotheses
independently of connectedness and effectivity. -/
theorem exists_actual_equivariant_coisotropic_linear_extension
    (A : LinearMap.BilinForm ℝ V₀) (B : LinearMap.BilinForm ℝ V₁)
    (j₀ : W→ₗ[ℝ]V₀) (j₁ : W→ₗ[ℝ]V₁)
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁)) (ρW : H→*(W≃L[ℝ]W))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (hj₀ : Injective j₀) (hj₁ : Injective j₁)
    (hEqu₀ : ∀ g t, ρ₀ g (j₀ t) = j₀ (ρW g t))
    (hEqu₁ : ∀ g t, ρ₁ g (j₁ t) = j₁ (ρW g t))
    (hA : A.Nondegenerate) (hB : B.Nondegenerate)
    (hAltA : A.IsAlt) (hAltB : B.IsAlt)
    (hPres₀ : ∀ g x y, A (ρ₀ g x) (ρ₀ g y) = A x y)
    (hPres₁ : ∀ g x y, B (ρ₁ g x) (ρ₁ g y) = B x y)
    (hC : actualCoisotropicTangentImage A j₀)
    (hCommon : ∀ t u, B (j₁ t) (j₁ u) = A (j₀ t) (j₀ u))
    (hDim : Module.finrank ℝ V₀ = Module.finrank ℝ V₁) :
    ∃ e : V₀≃L[ℝ]V₁,
      (∀ t, e (j₀ t) = j₁ t) ∧ (∀ x y, B (e x) (e y) = A x y) ∧
      (∀ g x, e (ρ₀ g x) = ρ₁ g (e x)) := by
  letI : MeasurableMul H :=
    ⟨fun h ↦ (continuous_const_mul h).measurable,fun h ↦ (continuous_mul_const h).measurable⟩
  let μ := actualCoisotropicUnitHaar H
  letI : IsProbabilityMeasure μ := ⟨actual_coisotropicUnitHaar_univ⟩
  letI : Measure.IsMulLeftInvariant μ := by
    dsimp only [μ,actualCoisotropicUnitHaar]
    infer_instance
  obtain ⟨L⟩ := exists_actual_tangentCrossComparison A B j₀ j₁ hB hj₀ hj₁ hCommon
  let C := actualHaarTangentCrossComparison μ A B j₀ j₁ ρ₀ ρ₁ ρW hρ₀ hρ₁
    hEqu₀ hEqu₁ hPres₀ hPres₁ L
  let P := actualCrossCorrectedMap C hA
  have hi : Injective P := actual_crossCorrectedMap_injective C hA hAltA hAltB hC
  let e := (P.linearEquivOfInjective hi hDim).toContinuousLinearEquiv
  refine ⟨e,?_,?_,?_⟩
  · intro t
    exact actual_crossCorrectedMap_fixes C hA hAltA hAltB t
  · intro x y
    exact actual_crossCorrectedMap_preserves C hA hAltA hAltB hC x y
  · intro g x
    have hJ (v : V₀) : C.lin (ρ₀ g v) = ρ₁ g (C.lin v) :=
      actual_haarCrossAverage_intertwines μ ρ₀ ρ₁ hρ₀ hρ₁ L.lin g v
    exact actual_crossCorrectedMap_intertwines C hA (ρ₀ g).toLinearEquiv (ρ₁ g).toLinearEquiv
      (hPres₀ g) (hPres₁ g) hJ x

#print axioms actual_coisotropicUnitHaar_univ
#print axioms exists_actual_equivariant_coisotropic_linear_extension
end CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

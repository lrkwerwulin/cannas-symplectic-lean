import CannasHarness.Chapter30ActualMarkedProperFreeValues
import CannasHarness.Chapter24WeightedDirectChartCompatibility

/-! Cannas, Chapter 30, §30.2, p.200:b009: properness plus free
reference fibre gives genuine freeness on whole nearby levels of
the original finite torus. Here each circle is the already defined
radian group ℝ/(2πℤ) with its actual group structure and topology. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup circlePhase circlePhase_cast)
open CannasHarness.Chapter24WeightedDirectChartCompatibility (unitPhase unitPhase_injective)
open CannasHarness.Chapter24WeightedNegativeLevelSlice (norm_circlePhase)

/-- The actual faithful norm-one character of the original circle. -/
def bookRadianComplexCharacter : RadianGroup →* ℂ :=
  (Units.coeHom ℂ).comp unitPhase

theorem actual_book_radian_complexCharacter_value (g : RadianGroup) :
    bookRadianComplexCharacter g = circlePhase (Multiplicative.toAdd g) := rfl

theorem actual_book_radian_complexCharacter_continuous : Continuous bookRadianComplexCharacter := by
  have h : Continuous (circlePhase : Radian → ℂ) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun r : ℝ => circlePhase (r : Radian))
    simp only [circlePhase_cast]
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact h

theorem actual_book_radian_complexCharacter_injective :
    Function.Injective bookRadianComplexCharacter := by
  intro g h hgh
  exact unitPhase_injective (Units.ext hgh)

/-- The original finite product of genuine radian circles. -/
abbrev BookRadianTorus (I : Type*) := I → RadianGroup

def bookRadianTorusCoordinateCharacter (I : Type*) (i : I) : BookRadianTorus I →* ℂ where
  toFun g := bookRadianComplexCharacter (g i)
  map_one' := bookRadianComplexCharacter.map_one
  map_mul' g h := bookRadianComplexCharacter.map_mul (g i) (h i)

def bookRadianTorusCharacterMarking (I : Type*) : BookUnitCharacterMarking (BookRadianTorus I) I where
  character := bookRadianTorusCoordinateCharacter I
  continuous_character i := actual_book_radian_complexCharacter_continuous.comp (continuous_apply i)
  unit_character i g := norm_circlePhase (Multiplicative.toAdd (g i))
  detects_one _ h := funext fun i =>
    actual_book_radian_complexCharacter_injective ((h i).trans bookRadianComplexCharacter.map_one.symm)

theorem actual_book_radian_torus_compact (I : Type*) : CompactSpace (BookRadianTorus I) := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  infer_instance

variable {I M F : Type*} [Finite I]
  [TopologicalSpace M] [T2Space M] [MulAction (BookRadianTorus I) M]
  [ContinuousSMul (BookRadianTorus I) M] [MetricSpace F]

/-- Literal original whole-level conclusion for any rank of torus,
independent of charts or of regularity of individual derivatives. -/
theorem actual_book_proper_original_torus_nearby_fibres_free
    (μ : M → F) (hμ : IsProperMap μ) {c : F}
    (hfree : ∀ x : M, μ x = c → ∀ g : BookRadianTorus I, g • x = x → g = 1) :
    ∃ ε > 0, ∀ t ∈ Metric.ball c ε, ∀ x : M, μ x = t →
      ∀ g : BookRadianTorus I, g • x = x → g = 1 := by
  letI := actual_book_radian_torus_compact I
  exact actual_book_proper_marked_nearby_fibres_free (bookRadianTorusCharacterMarking I) μ hμ hfree

/-- Printed zero-level version, applicable in particular to an
original proper smooth Hamiltonian moment map into its real dual. -/
theorem actual_book_proper_original_torus_zero_nearby_fibres_free [Zero F]
    (μ : M → F) (hμ : IsProperMap μ)
    (hfree : ∀ x : M, μ x = 0 → ∀ g : BookRadianTorus I, g • x = x → g = 1) :
    ∃ ε > 0, ∀ t ∈ Metric.ball (0:F) ε, ∀ x : M, μ x = t →
      ∀ g : BookRadianTorus I, g • x = x → g = 1 :=
  actual_book_proper_original_torus_nearby_fibres_free μ hμ hfree

end Cannas.ActualBookNearbyFree

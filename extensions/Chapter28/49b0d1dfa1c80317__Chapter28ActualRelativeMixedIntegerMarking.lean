import CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
import CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

variable {I J K : Type} [Fintype I] [Fintype J]
local notation "G" => StockMixedGroup I J

/-- The literal mixed-product phase integer marking, in free-then-
active order. Negative powers are genuine inverse-circle phases. -/
def actualMixedIntegerMarking (B : J⊕I→K→ℤ) (a : G) : K→Circle :=
  fun k↦∏ i : J⊕I,(Sum.elim a.1 a.2 i)^(B i k)

/-- Compose true relative phases with an actual signed integer torus
marking. Smoothness is intrinsic on the same relative set and never
requires extending an inverse across any collapsed coordinate. -/
theorem actualMixedIntegerMarking_contDiffOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : J⊕I→K→ℤ) (a : E→G) (S : Set E)
    (hFree : ∀j,ContDiffOn ℝ ∞ (fun x↦((a x).1 j:ℂ)) S)
    (hActive : ∀i,ContDiffOn ℝ ∞ (fun x↦((a x).2 i:ℂ)) S)
    (k : K) : ContDiffOn ℝ ∞ (fun x↦(actualMixedIntegerMarking B (a x) k:ℂ)) S := by
  have hP : ContDiffOn ℝ ∞ (fun x↦∏i : J⊕I,
      signedPhasePolynomial (B i k) ((Sum.elim (a x).1 (a x).2 i : Circle):ℂ)) S := by
    apply contDiffOn_prod
    intro i _
    apply (signedPhasePolynomial_contDiff (B i k)).comp_contDiffOn
    cases i with
    | inl j => exact hFree j
    | inr i => exact hActive i
  apply hP.congr
  intro x _
  simp only [signedPhasePolynomial_circle]
  exact map_prod Circle.coeHom _ _

end CannasHarness.Chapter28ActualRelativeMixedIntegerMarking

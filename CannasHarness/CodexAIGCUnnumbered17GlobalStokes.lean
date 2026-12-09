import CannasHarness.CodexAIGCUnnumbered17TopFormLinearity
import CannasHarness.CodexAIGCUnnumbered17LocalStokes

/-! Cannas da Silva §17.1, PDF106–107: compact boundaryless Stokes
for native smooth forms, with the actual partition-based top integral. -/
set_option autoImplicit false
noncomputable section

open Set MeasureTheory Module
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17GlobalStokes

open Ch17TopFormPartition Ch17CompactTopIntegral Ch17TopFormLinearity
  Ch17LocalStokes Ch17HodgeOverlap Ch17IntegratedAdjoint CompactEuclideanStokes
  Ch17VariableHodgeStar

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Compact boundaryless Stokes for the genuine manifold exterior
derivative and the canonical top integral on a positive atlas modeled
on `Fin (n+1) → ℝ`, with standard ordered basis and volume. -/
theorem compactTopIntegral_exteriorDerivative_eq_zero
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin (n+1))) M)
    (A : Form (Coordinates n) M n) (hA : A.IsSmooth) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin (n+1))) A.exteriorDerivative = 0 := by
  let b := Pi.basisFun ℝ (Fin (n+1))
  let P := (compactChartCutoffs (E := Coordinates n) (M := M)).2
  have hsum := compactTopIntegral_derivative_sum_weighted volume b
    (rfl : n+1=n+1) P (⟨A, hA⟩ : SmoothForms n)
  change compactTopIntegral volume b A.exteriorDerivative =
    ∑ i, compactTopIntegral volume b (weightForm (P.weight i) A).exteriorDerivative at hsum
  rw [hsum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (weightForm (P.weight i) A).IsSmooth :=
    weightForm_isSmooth _ (P.smooth i) A hA
  have htop := realExteriorDerivative_isSmooth _ hi
  rw [compactTopIntegral_eq_partition volume b ho _ htop P]
  apply finiteTopIntegral_exteriorDerivative_singleChart_eq_zero ho _ hi P (P.center i)
    (P.compact i) (P.subordinate i)
  intro x hx
  have hz : P.weight i x = 0 := by
    by_contra h
    exact hx (subset_tsupport (P.weight i) h)
  simp [weightForm, hz]

/-- Stokes premise for the existing adjoint interface is discharged by
the actual compact integral. The ambient linear extension takes its
actual integral values on all smooth arguments by the earlier theorem. -/
theorem compactTopIntegralExtension_vanishesOnExactTop
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin (n+1))) M) :
    VanishesOnExactTop
      (compactTopIntegralExtension (M := M) volume (Pi.basisFun ℝ (Fin (n+1)))) := by
  intro j hj A hA
  have he : j = n := Nat.succ.inj hj
  subst j
  change compactTopIntegralExtension volume (Pi.basisFun ℝ (Fin (n+1))) A.exteriorDerivative = 0
  rw [compactTopIntegralExtension_apply_of_smooth volume _ _ (realExteriorDerivative_isSmooth _ hA)]
  exact compactTopIntegral_exteriorDerivative_eq_zero ho A hA

/-- The integrated adjoint identity with the actual top integral.
The analytic Stokes premise is gone; a top-degree Leibniz theorem for
the existing wedge is still the separate algebraic premise. -/
theorem compactTopIntegral_hodgeAdjoint_of_leibniz {k l : ℕ}
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin (n+1))) M)
    (h : k+(l+1)=n+1) (g : RiemannianMetric (Coordinates n) M)
    (hg : MetricCoefficientsSmooth (Pi.basisFun ℝ (Fin (n+1))) g)
    (hL : TopGradedLeibniz (M := M) (Pi.basisFun ℝ (Fin (n+1))))
    (A : Form (Coordinates n) M k) (B : Form (Coordinates n) M (k+1))
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    let b := Pi.basisFun ℝ (Fin (n+1))
    let h' : (k+1)+l=n+1 := by omega
    compactTopIntegral volume b (formWedgeTo b h' A.exteriorDerivative (manifoldHodgeStar b h' g B)) =
      compactTopIntegral volume b (formWedgeTo b h A
        (manifoldHodgeStar b h g (manifoldMetricCodifferential b (by omega) g B))) := by
  dsimp only
  let b := Pi.basisFun ℝ (Fin (n+1))
  have h' : (k+1)+l=n+1 := by omega
  let I := compactTopIntegralExtension (M := M) volume b
  have he := integratedHodgePairing_adjoint b ho h g hg I
    (compactTopIntegralExtension_vanishesOnExactTop ho) hL A B hA hB
  unfold integratedHodgePairing at he
  have hleft := formWedgeTo_isSmooth b h' _ _ (realExteriorDerivative_isSmooth A hA)
    (manifoldHodgeStar_isSmooth b ho h' g hg B hB)
  have hδ := manifoldMetricCodifferential_isSmooth b ho (show k+1≤n+1 by omega) g hg B hB
  have hright := formWedgeTo_isSmooth b h _ _ hA
    (manifoldHodgeStar_isSmooth b ho h g hg _ hδ)
  simpa only [I, compactTopIntegralExtension_apply_of_smooth volume b _ hleft,
    compactTopIntegralExtension_apply_of_smooth volume b _ hright] using he

#print axioms compactTopIntegral_hodgeAdjoint_of_leibniz
#print axioms compactTopIntegral_exteriorDerivative_eq_zero
#print axioms compactTopIntegralExtension_vanishesOnExactTop

end CannasHarness.Smooth.Ch17GlobalStokes

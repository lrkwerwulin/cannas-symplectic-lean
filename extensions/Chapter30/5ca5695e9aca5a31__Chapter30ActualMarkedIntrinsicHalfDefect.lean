import CannasHarness.Chapter30ActualMarkedChartDefectSolve
import CannasHarness.Chapter30ActualMarkedHaarCrossAverage

/-! The analytic local solve is the very same intrinsic unique
half-defect map. Its coordinate descriptions therefore agree
through the actual tangent trivializations, without supplied
transition compatibility or pointwise choices of a smooth map. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualFixedFibreJet
open CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- The literal coisotropic condition on the true image of the
common tangent under the original derivative. -/
def ActualMarkedCoisotropic
    (i : C^∞⟮IZ,Z;IM,M⟯) (ω₀ : SymplecticForm E M) : Prop :=
  ∀ (z : Z) (v : E), (∀ w : W, Form.eval₂ ω₀.form (i z) v (actualMarkedEmbeddingJet i z w) = 0) →
    ∃ w : W, actualMarkedEmbeddingJet i z w = v

/-- Pointwise use of the genuinely given mixed map (no new selection). -/
def actualMarkedPointCross
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) (z : Z) :
    ActualTangentCrossComparison (actualNativeFibreBilin ω₀.form (i₀ z)) (actualNativeFibreBilin ω₁.form (i₁ z))
      (actualMarkedEmbeddingJet i₀ z).toLinearMap (actualMarkedEmbeddingJet i₁ z).toLinearMap where
  lin := (L z).toLinearMap
  fixes := hCross.1 z
  cross := fun v w ↦ by
    simpa only [actual_nativeFibreBilin_eval,ContinuousLinearMap.coe_coe] using hCross.2 z v w

/-- The intrinsic half-defect on the actual source tangent fibre
at each z, viewed as a native continuous-linear fibre map. -/
def actualMarkedHalfDefect
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) (z : Z) : E→L[ℝ]E :=
  LinearMap.toContinuousLinearMap (actualCrossHalfCorrection (actualMarkedPointCross i₀ i₁ ω₀ ω₁ L hCross z)
    (actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ z)))

theorem actual_markedHalfDefect_pair
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) (z : Z) (u v : E) :
    Form.eval₂ ω₀.form (i₀ z) (show E from actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z u) v =
      (1/2 : ℝ) * (Form.eval₂ ω₀.form (i₀ z) u v - Form.eval₂ ω₁.form (i₁ z) (L z u) (L z v)) := by
  have h := actual_crossHalfCorrection_pair (actualMarkedPointCross i₀ i₁ ω₀ ω₁ L hCross z)
    (actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ z)) u v
  simpa only [actualMarkedHalfDefect,actual_crossDefect_apply,actualMarkedPointCross,
    LinearMap.coe_toContinuousLinearMap',ContinuousLinearMap.coe_coe,actual_nativeFibreBilin_eval] using h

theorem actual_markedCoisotropic_linear
    (i : C^∞⟮IZ,Z;IM,M⟯) (ω₀ : SymplecticForm E M) (hc : ActualMarkedCoisotropic i ω₀) (z : Z) :
    actualCoisotropicTangentImage (actualNativeFibreBilin ω₀.form (i z)) (actualMarkedEmbeddingJet i z).toLinearMap := by
  intro v hv
  exact hc z v (fun w ↦ (actual_nativeFibreBilin_eval ω₀.form (i z) v (actualMarkedEmbeddingJet i z w)).symm.trans (hv w))

theorem actual_markedHalfDefect_square_zero
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) (hc : ActualMarkedCoisotropic i₀ ω₀)
    (z : Z) (u : E) :
    actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z
      (actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z u) = 0 :=
  actual_crossHalfCorrection_square_zero (actualMarkedPointCross i₀ i₁ ω₀ ω₁ L hCross z)
    (actual_nativeFibreBilin_nondegenerate ω₀.form ω₀.isSymplectic.2.2 (i₀ z))
    (actual_nativeFibreBilin_alt ω₀.form (i₀ z)) (actual_nativeFibreBilin_alt ω₁.form (i₁ z))
    (actual_markedCoisotropic_linear i₀ ω₀ hc z) u

/-- What the proved smooth literal chart solve computes: the
intrinsic correction written in the same source frame. -/
theorem actual_markedChartHalfDefect_eq_intrinsic
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (p₀ : M) (p₁ : N) (z : Z) (hz₀ : z ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet)
    (hz₁ : z ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet) (u : E) :
    actualMarkedChartHalfDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u =
      (actualMarkedAmbientFrame i₀ p₀).continuousLinearMapAt ℝ z
        (show E from actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z ((actualMarkedAmbientFrame i₀ p₀).symmL ℝ z u)) := by
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  let J : E→L[ℝ]E := e₀.symmL ℝ z
  let K : E→L[ℝ]E := e₀.continuousLinearMapAt ℝ z
  let Q : F→L[ℝ]F := e₁.symmL ℝ z
  let A := actualMarkedChartFlat ω₀.form i₀ p₀ z
  let B := actualMarkedChartFlat ω₁.form i₁ p₁ z
  let X := actualMarkedChartLinear i₀ i₁ L p₀ p₁ z
  let H := actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z
  have hInv : A.IsInvertible :=
    actual_markedChartFlat_isInvertible ω₀.form ω₀.isSymplectic.2.2 i₀ p₀ z hz₀
  have hX (v : E) : Q (X v) = L z (J v) := e₁.symmL_continuousLinearMapAt hz₁ _
  have hJ (v : E) : J (K v) = v := e₀.symmL_continuousLinearMapAt hz₀ _
  have hA (v w : E) : A v w = Form.eval₂ ω₀.form (i₀ z) (J v) (J w) :=
    actual_markedChartFlat_eval ω₀.form i₀ p₀ z hz₀ v w
  have hB (v w : F) : B v w = Form.eval₂ ω₁.form (i₁ z) (Q v) (Q w) :=
    actual_markedChartFlat_eval ω₁.form i₁ p₁ z hz₁ v w
  change A.inverse ((1/2:ℝ) • (actualMarkedChartDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u)) =
    K (H (J u))
  apply hInv.inverse_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ) * actualMarkedChartDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u v =
    A (K (H (J u))) v
  have hD : actualMarkedChartDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u v =
      A u v - B (X u) (X v) := actual_markedChartDefect_eval ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u v
  rw [hD,hA,hB,hA,hJ,hX,hX]
  exact (actual_markedHalfDefect_pair i₀ i₁ ω₀ ω₁ L hCross z (J u) (J v)).symm

#print axioms actual_markedHalfDefect_pair
#print axioms actual_markedCoisotropic_linear
#print axioms actual_markedHalfDefect_square_zero
#print axioms actual_markedChartHalfDefect_eq_intrinsic
end CannasHarness.Smooth.Ch30ActualMarkedBundles

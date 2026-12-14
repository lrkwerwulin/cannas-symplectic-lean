import CannasHarness.Chapter30ActualMarkedMixedTransport

/-! The very same normalized compact Haar integral preserves the
actual marked tangent and each true original mixed pairing.
Evaluation with a fixed marked slot is the continuous-linear
evaluation of the original alternating tensor, so it commutes
with the genuine Bochner integral. No full symplectic comparison
or existence of the input map is asserted. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Bundle Topology MeasureTheory Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

section Slot
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Fix the second (marked) slot of the literal ambient two-form. -/
def actualMarkedRightSlot (om : Form F N 2) (p : N) (w : F) : F→L[ℝ]ℝ :=
  (om p).toContinuousLinearMap ![0,w] (0 : Fin 2)

theorem actual_markedRightSlot_apply (om : Form F N 2) (p : N) (u w : F) :
    actualMarkedRightSlot om p w u = Form.eval₂ om p u w := by
  change om p (Function.update ![0,w] (0 : Fin 2) u) = om p ![u,w]
  apply congrArg (om p)
  funext j
  fin_cases j <;> simp [Function.update]

end Slot

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

variable [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace F]

/-- Mass one of the actual full-group Haar, not a rescaling
of the marked vectors. This identity does not require L smooth. -/
theorem actual_markedUnitHaarAverageValue_marking
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hLmark : ∀ z w, L z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w)
    (z : Z) (w : W) :
    actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G) z
      (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w := by
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  calc
    _ = ∫ _ : G, actualMarkedEmbeddingJet i₁ z w ∂ν :=
      integral_congr_ae <| Eventually.of_forall fun g ↦ actual_markedHaarIntegrandValue_marking
        a b₀ b₁ i₀ i₁ L he₀ he₁ hLmark g z w
    _ = _ := by rw [integral_const]; simp [measureReal_def]

/-- The actual average composes with the original marked
differential in the true pulled-back total spaces. -/
theorem actual_markedUnitHaarAverageTotal_marking
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hLmark : ∀ z w, L z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w)
    (t : TangentBundle IZ Z) :
    actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G)
      (actualMarkedTangentDerivative i₀ t) = actualMarkedTangentDerivative i₁ t := by
  rcases t with ⟨z,w⟩
  exact congrArg (fun v : F ↦ (⟨z,v⟩ : ActualMarkedTangentBundle i₁))
    (actual_markedUnitHaarAverageValue_marking a b₀ b₁ i₀ i₁ L he₀ he₁ hLmark z w)

variable [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [Group G] in
/-- The two linear constraints on the given native smooth comparison:
correct marking, and form preservation when the second vector comes
from the true common marked tangent. -/
def ActualMarkedCrossExtension
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N) (L : Z→E→L[ℝ]F) : Prop :=
  (∀ (z : Z) (w : W),
    L z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w) ∧
  ∀ (z : Z) (v : E) (w : W),
    Form.eval₂ ω₁.form (i₁ z) (L z v) (actualMarkedEmbeddingJet i₁ z w) =
      Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w)

/-- The genuine pairing of the same Haar integral, with the
actual marked slot. Interchange with the native continuous-linear
functional at this point, then integrate the resulting constant. -/
theorem actual_markedUnitHaarAverageValue_mixed
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hPres₀ : b₀.IsSymplectic ω₀) (hPres₁ : b₁.IsSymplectic ω₁)
    (hLcross : ∀ (z : Z) (v : E) (w : W),
      Form.eval₂ ω₁.form (i₁ z) (L z v) (actualMarkedEmbeddingJet i₁ z w) =
        Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w))
    (z : Z) (v : E) (w : W) :
    Form.eval₂ ω₁.form (i₁ z) (show F from actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G) z v)
      (actualMarkedEmbeddingJet i₁ z w) = Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w) := by
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  let T := actualMarkedRightSlot ω₁.form (i₁ z) (actualMarkedEmbeddingJet i₁ z w)
  let f := actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v
  let c := Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w)
  have hInt : Integrable f ν := actual_markedHaarIntegrandValue_integrable a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν z v
  calc
    _ = T (∫ g : G, f g ∂ν) := (actual_markedRightSlot_apply ω₁.form (i₁ z) _ _).symm
    _ = ∫ g : G, T (f g) ∂ν := (T.integral_comp_comm hInt).symm
    _ = ∫ _ : G, c ∂ν := integral_congr_ae <| Eventually.of_forall fun g ↦
      (actual_markedRightSlot_apply ω₁.form (i₁ z) (f g) (actualMarkedEmbeddingJet i₁ z w)).trans
        (actual_markedHaarIntegrandValue_mixed a b₀ b₁ i₀ i₁ L he₀ he₁ ω₀ ω₁ hPres₀ hPres₁ hLcross g z v w)
    _ = _ := by rw [integral_const]; simp [measureReal_def,c]

/-- The already constructed smooth Haar-averaged CLM family
satisfies both actual linear constraints given on the input L. -/
theorem actual_markedUnitHaarAveragedLinear_crossExtension
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hPres₀ : b₀.IsSymplectic ω₀) (hPres₁ : b₁.IsSymplectic ω₁)
    (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) :
    letI : IsProbabilityMeasure (actualMarkedUnitHaar G) := ⟨actual_markedUnitHaar_univ⟩
    ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁
      (actualMarkedHaarAveragedLinear a b₀ b₁ i₀ i₁ L he₀ he₁ hL (actualMarkedUnitHaar G)) := by
  exact ⟨actual_markedUnitHaarAverageValue_marking a b₀ b₁ i₀ i₁ L he₀ he₁ hCross.1,
    actual_markedUnitHaarAverageValue_mixed a b₀ b₁ i₀ i₁ L he₀ he₁ hL ω₀ ω₁ hPres₀ hPres₁ hCross.2⟩

#print axioms actual_markedRightSlot_apply
#print axioms actual_markedUnitHaarAverageValue_marking
#print axioms actual_markedUnitHaarAverageTotal_marking
#print axioms actual_markedUnitHaarAverageValue_mixed
#print axioms actual_markedUnitHaarAveragedLinear_crossExtension
end CannasHarness.Smooth.Ch30ActualMarkedBundles

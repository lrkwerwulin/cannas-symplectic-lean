import CannasHarness.Chapter30ActualLocalSmoothLeftInverse
import CannasHarness.Chapter30ActualMarkedMixedTransport

/-! Genuine coordinates of the original embedding derivative
from the common tangent bundle, including the inverse lift
back to the actual fibre. The smooth split and corresponding
projection are then constructed on a true chart neighborhood. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)

def actualMarkedBaseIdentity (W Z : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] : C^∞⟮𝓘(ℝ,W),Z;𝓘(ℝ,W),Z⟯ :=
  ⟨id,contMDiff_id⟩

local notation "idZ" => actualMarkedBaseIdentity W Z

variable [IsManifold 𝓘(ℝ,W) ∞ Z] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The family of actual derivatives really defines a smooth
bundle map: use the genuine lift of the identity pullback and
the actual original marked tangent map. -/
theorem actual_markedEmbeddingJet_total_contMDiff (i : C^∞⟮IZ,Z;IM,M⟯) :
    ContMDiff ((IZ).prod IZ) ((IZ).prod IM) ∞
      (actualMarkedLinearTotalMap idZ i (actualMarkedEmbeddingJet i)) :=
  (actual_markedTangentDerivative_contMDiff i).comp (actual_markedTangentLift_contMDiff idZ)

/-- Genuine operator expression of the actual embedding derivative
between the chosen true common-base chart and ambient-induced chart. -/
def actualMarkedEmbeddingChartJet (i : C^∞⟮IZ,Z;IM,M⟯)
    (q : Z) (p : M) : Z→W→L[ℝ]E :=
  actualMarkedChartLinear idZ i (actualMarkedEmbeddingJet i) q p

theorem actual_markedEmbeddingChartJet_contMDiffOn [FiniteDimensional ℝ W]
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : Z) (p : M) :
    ContMDiffOn IZ 𝓘(ℝ,W→L[ℝ]E) ∞ (actualMarkedEmbeddingChartJet i q p)
      ((actualMarkedAmbientFrame idZ q).baseSet ∩ (actualMarkedAmbientFrame i p).baseSet) :=
  actual_markedChartLinear_contMDiffOn idZ i (actualMarkedEmbeddingJet i) q p
    (actual_markedEmbeddingJet_total_contMDiff i)

/-- The original derivative is recovered by applying the actual
inverse ambient frame to its coordinate value. -/
theorem actual_markedEmbeddingChartJet_inverse_eval
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : Z) (p : M) (z : Z)
    (hM : z ∈ (actualMarkedAmbientFrame i p).baseSet) (u : W) :
    (actualMarkedAmbientFrame i p).symmL ℝ z (actualMarkedEmbeddingChartJet i q p z u) =
      actualMarkedEmbeddingJet i z ((actualMarkedAmbientFrame idZ q).symmL ℝ z u) :=
  (actualMarkedAmbientFrame i p).symmL_continuousLinearMapAt hM _

theorem actual_markedEmbeddingChartJet_injective
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : Z) (p : M) (z : Z)
    (hZ : z ∈ (actualMarkedAmbientFrame idZ q).baseSet)
    (hM : z ∈ (actualMarkedAmbientFrame i p).baseSet)
    (hi : Injective (actualMarkedEmbeddingJet i z)) :
    Injective (actualMarkedEmbeddingChartJet i q p z) := by
  intro u v h
  let e := actualMarkedAmbientFrame idZ q
  let J := actualMarkedEmbeddingJet i z
  have hI : J (e.symmL ℝ z u) = J (e.symmL ℝ z v) :=
    (actual_markedEmbeddingChartJet_inverse_eval i q p z hM u).symm.trans
      ((congrArg ((actualMarkedAmbientFrame i p).symmL ℝ z) h).trans
        (actual_markedEmbeddingChartJet_inverse_eval i q p z hM v))
  calc
    u = e.continuousLinearMapAt ℝ z (e.symmL ℝ z u) := (e.continuousLinearMapAt_symmL hZ u).symm
    _ = e.continuousLinearMapAt ℝ z (e.symmL ℝ z v) := congrArg (e.continuousLinearMapAt ℝ z) (hi hI)
    _ = v := e.continuousLinearMapAt_symmL hZ v

/-- True smooth left split and image projection for the actual
covariant chart derivative near the chosen base point. Neither
a local choice of complement nor a global projection is assumed. -/
theorem exists_actual_markedEmbeddingChart_localSplit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : Z) (p : M) (z₀ : Z)
    (hZ : z₀ ∈ (actualMarkedAmbientFrame idZ q).baseSet)
    (hM : z₀ ∈ (actualMarkedAmbientFrame i p).baseSet)
    (hi : Injective (actualMarkedEmbeddingJet i z₀)) :
    let J := actualMarkedEmbeddingChartJet i q p
    ∃ V : Set Z, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ (actualMarkedAmbientFrame idZ q).baseSet ∩ (actualMarkedAmbientFrame i p).baseSet ∧
      ∃ Q : Z→E→L[ℝ]W, ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]W) ∞ Q V ∧
      (∀ z ∈ V, (Q z).comp (J z) = ContinuousLinearMap.id ℝ W) ∧
      ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]E) ∞ (actualLocalMarkedProjection J Q) V ∧
      ∀ z ∈ V, range (actualLocalMarkedProjection J Q z) = range (J z) ∧
        (actualLocalMarkedProjection J Q z).comp (actualLocalMarkedProjection J Q z) =
          actualLocalMarkedProjection J Q z := by
  let U := (actualMarkedAmbientFrame idZ q).baseSet ∩ (actualMarkedAmbientFrame i p).baseSet
  let J := actualMarkedEmbeddingChartJet i q p
  have hU : IsOpen U := (actualMarkedAmbientFrame idZ q).open_baseSet.inter (actualMarkedAmbientFrame i p).open_baseSet
  have hJ : ContMDiffOn IZ 𝓘(ℝ,W→L[ℝ]E) ∞ J U := actual_markedEmbeddingChartJet_contMDiffOn i q p
  obtain ⟨V,hV,hzV,hVU,Q,hQ,hSplit⟩ := exists_actual_smooth_local_leftInverse
    J U hU z₀ ⟨hZ,hM⟩ hJ (actual_markedEmbeddingChartJet_injective i q p z₀ hZ hM hi)
  exact ⟨V,hV,hzV,hVU,Q,hQ,hSplit,actual_localMarkedProjection_contMDiffOn J Q V (hJ.mono hVU) hQ,
    fun z hz ↦ actual_localMarkedProjection_range_idempotent J Q z (hSplit z hz)⟩

#print axioms actual_markedEmbeddingJet_total_contMDiff
#print axioms actual_markedEmbeddingChartJet_contMDiffOn
#print axioms actual_markedEmbeddingChartJet_inverse_eval
#print axioms actual_markedEmbeddingChartJet_injective
#print axioms exists_actual_markedEmbeddingChart_localSplit
end CannasHarness.Smooth.Ch30ActualMarkedBundles

import CannasHarness.Chapter09NormalCotangentComplete
import CannasHarness.Chapter13SmoothMetricExhaustion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalCotangentBook
open Ch09NormalCotangentComplete Ch13SmoothMetricExhaustion
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)

/-- The printed9.1 conclusion in the standard manifold category,
with the auxiliary metric chosen internally from the already proved
native existence theorem. No metric, atlas, inverse or normal
splitting is supplied as an extra input. -/
theorem theorem_9_1_without_supplied_metric (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ (g : SmoothRiemannianMetric E M)
      (a : ChartedSpace E (OrthogonalNormalBundle S g)),
      letI := a
      ∃ _ : IsManifold IE ∞ (OrthogonalNormalBundle S g),
        IsOrthogonalNormalAtlas S g ∧
          ∃ (e : OrthogonalNormalBundle S g ≃ₘ⟮IE,IC⟯ CotangentBundle F N)
            (L : ∀ p : N, orthogonalNormalFiber S g p ≃ₗ[ℝ] CotangentFiber F N p),
            ∀ (p : N) (v : orthogonalNormalFiber S g p),
              e (orthogonalNormalPoint p v)=⟨p,L p v⟩ ∧
                ∀ u : F, L p v u=
                  Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u) := by
  obtain ⟨g⟩ := smoothMetric_exists (E := E) (M := M)
  obtain ⟨a,h⟩ := theorem_9_1 S g w hLag
  exact ⟨g,a,h⟩

#print axioms theorem_9_1_without_supplied_metric
end CannasHarness.Smooth.Ch09NormalCotangentBook

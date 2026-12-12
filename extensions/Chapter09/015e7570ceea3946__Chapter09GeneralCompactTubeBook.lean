import CannasHarness.Chapter09IntrinsicCompactTube
import CannasHarness.Chapter13SmoothMetricExhaustion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralCompactTubeBook
open Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)

/-- Compactness proves the required properness of the actual injective
immersion, so a separate closed-embedding witness is not a final input. -/
def compactSubmanifold (i : N→M) (hi : IsImmersion (E := E) (F := F) i)
    (hinj : Function.Injective i) : ClosedSubmanifold F N E M where
  inclusion := i
  closedEmbedding := ⟨hi,hinj,fun _ hK=>hi.1.continuous.isProperMap.isCompact_preimage hK⟩

/-- Standard compact9.2 from ORIGINAL injective-immersion data only.
The actual smooth positive metric is chosen from the accepted compact-
exhaustion construction. Empty submanifolds are included intrinsically;
no Nonempty, symplectic, Lagrangian, metric, normal atlas, local addition,
invertible derivative, tube or inverse premise remains. -/
theorem original_compact_tubular (i : N→M) (hi : IsImmersion (E := E) (F := F) i)
    (hinj : Function.Injective i) :
    ∃ (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M),
      S.inclusion=i ∧
      letI := nativeAtlas S g
      ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
        (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
        (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
        ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=i p := by
  let S := compactSubmanifold i hi hinj
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  exact ⟨S,g,rfl,Ch09IntrinsicCompactTube.compact_intrinsic_normal_tubular S g⟩

#print axioms compactSubmanifold
#print axioms original_compact_tubular
end CannasHarness.Smooth.Ch09GeneralCompactTubeBook

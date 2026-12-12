import CannasHarness.Chapter09NoncompactNormalTube
import CannasHarness.Chapter13SmoothMetricExhaustion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NoncompactTubeBook
open Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- A genuine original proper injective immersion supplies the existing
closed-submanifold data; it need not have a compact source. -/
def properSubmanifold (i : N→M) (hi : IsImmersion (E := E) (F := F) i)
    (hinj : Function.Injective i) (hproper : IsProperMap i) : ClosedSubmanifold F N E M where
  inclusion := i
  closedEmbedding := ⟨hi,hinj,fun _ hK=>hproper.isCompact_preimage hK⟩

/-- Noncompact9.2 for actual properly embedded original submanifolds,
INCLUDING EMPTY N, with the actual metric and smooth normal atlas
constructed. No compactness, Nonempty, metric, local addition, tube,
inverse, symplectic or Lagrangian premise is supplied. Properness
remains explicit, so the theorem is not credited for nonproper
embedded submanifolds mentioned by the broad printed wording. -/
theorem original_proper_tubular (i : N→M) (hi : IsImmersion (E := E) (F := F) i)
    (hinj : Function.Injective i) (hproper : IsProperMap i) :
    ∃ (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M),
      S.inclusion=i ∧
      letI := nativeAtlas S g
      ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
        (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
        (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
        ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=i p := by
  let S := properSubmanifold i hi hinj hproper
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  exact ⟨S,g,rfl,Ch09NoncompactNormalTube.intrinsic_noncompact_normal_tubular S g⟩

#print axioms properSubmanifold
#print axioms original_proper_tubular
end CannasHarness.Smooth.Ch09NoncompactTubeBook

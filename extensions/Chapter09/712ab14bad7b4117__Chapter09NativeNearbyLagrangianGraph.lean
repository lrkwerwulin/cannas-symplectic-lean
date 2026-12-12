import CannasHarness.Chapter09ActualGraphReparametrization
import CannasHarness.Chapter09NativeC1IdentityDiffeomorphism
import CannasHarness.Chapter09NativeTangentUniformity
import Mathlib.Topology.UniformSpace.OfCompactT2
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeNearbyLagrangianGraph
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09WeinsteinNativeC1Transfer
open Ch09NativeC1IdentityDiffeomorphism Ch09ActualGraphReparametrization
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [UniformSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local notation "TM" => TangentBundle IE M
local notation "TN" => TangentBundle IF N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

/-- TRUE original-style C1 neighborhood of an original compact Lagrangian
has an ACTUAL closed one-form graph in the genuinely constructed Weinstein
chart, after a genuinely constructed native base diffeomorphism. No chart,
graph, projection inverse, coordinate estimate or chosen one-form is supplied.
It gives EXACT original intersection=actual one-form zero-set image.
This is not yet the two-zero consequence requiring H1=0 and non-singleton. -/
theorem actual_nearby_lagrangian_graph (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace TM) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TM)) :
    ∃ r : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N, zero p ∈ r.source ∧ S.inclusion p ∈ r.target ∧ r (zero p) = S.inclusion p) ∧
      (∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w.form q =
        canonicalCotangentForm (E := F) (M := N) q) ∧
      ∃ A ∈ u.uniformity, ∃ K : Set TN, IsCompact K ∧ ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near A K W T.inclusion S.inclusion →
          ∃ (ψ : N ≃ₘ⟮IF,IF⟯ N) (μ : Form F N 1),
            (ψ : N → N) = projection r ∘ T.inclusion ∧ μ.IsSmooth ∧ μ.IsClosed ∧
            Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
              cotangentSection μ ∘ (ψ : N → N) ∧
            (∀ p, cotangentSection μ p ∈ r.source) ∧
            T.inclusion = (r : C → M) ∘ cotangentSection μ ∘ (ψ : N → N) ∧
            range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} := by
  letI : T2Space N := T2Space.of_injective_continuous S.closedEmbedding.2.1 S.closedEmbedding.1.1.continuous
  obtain ⟨vt,hvt⟩ := Ch09NativeTangentUniformity.exists_native_tangent_uniformity (F := F) (N := N)
  obtain ⟨B,hB,K,hK,D,hD,hDiff⟩ := actual_c1_identity_diffeomorphism (E := F) (N := N) vt hvt
  obtain ⟨r,hr,hPB,A,hA,W,hW,hControl⟩ := actual_weinstein_c1_projection S w hLag
    u hu ut hut (inferInstance : UniformSpace N) rfl vt hvt K hK B hB D hD
  refine ⟨r,hr,hPB,A,hA,K,hK,W,hW,?_⟩
  intro T hTL hNear
  obtain ⟨hT,hLrange,hL,hIso,hρ,hC1⟩ := hControl T hTL hNear
  obtain ⟨ψ,hψ⟩ := hDiff (projection r ∘ T.inclusion) hρ hC1
  have hπ : (fun z : C => z.proj) ∘ Ch09PartialCotangentProjection.cotangentLift r T.inclusion = (ψ : N → N) :=
    hψ.symm
  obtain ⟨μ,hμ,hClosed,hGraph⟩ := reparametrize_actual_lift
    (Ch09PartialCotangentProjection.cotangentLift r T.inclusion) hL hIso ψ hπ
  refine ⟨ψ,μ,hψ,hμ,hClosed,hGraph,?_,?_,?_⟩
  · intro p
    have h := hLrange (ψ.symm p)
    have he := congrFun hGraph (ψ.symm p)
    change Ch09PartialCotangentProjection.cotangentLift r T.inclusion (ψ.symm p) =
      cotangentSection μ (ψ (ψ.symm p)) at he
    rw [ψ.apply_symm_apply] at he
    exact he ▸ h
  · funext p
    have hBack : r (Ch09PartialCotangentProjection.cotangentLift r T.inclusion p) = T.inclusion p :=
      r.toPartialEquiv.right_inv (hT p)
    rw [congrFun hGraph p] at hBack
    exact hBack.symm
  · exact actual_intersection_zero_set S T r (fun p => (hr p).1) (fun p => (hr p).2.2) hT ψ μ hGraph

#print axioms actual_nearby_lagrangian_graph
end CannasHarness.Smooth.Ch09NativeNearbyLagrangianGraph

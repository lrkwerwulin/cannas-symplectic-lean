import CannasHarness.Chapter09GraphC1Transfer
import CannasHarness.Chapter09NearbyLagrangianIntersectionsRepaired
import CannasHarness.Chapter09NativeTangentUniformity
import Mathlib.Topology.UniformSpace.OfCompactT2
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NearbySymplectomorphismFixedPointsRepaired
open Ch03GraphLagrangianComplete Ch03TwistedProductSymplectic Ch09GraphC1Transfer
open Ch09NearbyLagrangianIntersectionsRepaired Ch09NativeTangentUniformity

/-- Pure literal point identification in the ACTUAL graph/diagonal
intersection, not a supplied fixed-point or graph-equivalence witness. -/
theorem actual_graph_diagonal_fixed {X : Type*} (f : X→X) (z : X×X)
    (hGraph : z ∈ range (fun p : X => (p,f p)))
    (hDiagonal : z ∈ range (fun p : X => (p,p))) :
    f z.1 = z.1 ∧ z = (z.1,z.1) := by
  rcases hGraph with ⟨a,rfl⟩
  rcases hDiagonal with ⟨p,hp⟩
  have hpa : p = a := congrArg Prod.fst hp
  have hpf : p = f a := congrArg Prod.snd hp
  have hfa : f a = a := hpf.symm.trans hpa
  exact ⟨hfa,Prod.ext rfl hfa⟩

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Nontrivial M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,E×E)
local notation "TM" => TangentBundle IE M
local notation "TP" => TangentBundle IP (M×M)
local instance productCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (M×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M M

/-- FULL REPAIRED9.6 in the EXACT historical original-style C1 API, with
explicit essential NON-SINGLETON M. The old unrestricted point signature
is false and remains unchanged in its separate counterexample archive.

Actual3.8 constructs the real graph/diagonal Lagrangians in the true
omega-minus-omega product. Actual9.7 uses the ORIGINAL H1(M), not H1 of
the product or an assumed cohomology isomorphism. The true native C1 graph
transfer is proved from actual product tangent topology/derivatives.
Two DISTINCT original graph/diagonal intersections then give two DISTINCT
true fixed points of the ORIGINAL symplectomorphism. No graph-nearness,
projection inverse, primitive, intersection or fixed-point witness is given. -/
theorem repaired_nearby_symplectomorphisms_fixed_points_9_6
    (w : SymplecticForm E M) (u : UniformSpace M) (ut : UniformSpace TM) :
    nearbySymplectomorphismsFixedPointsStatement w u ut := by
  intro hu hut hH
  let v : UniformSpace (M×M) := uniformSpaceOfCompactR1
  obtain ⟨vt,hvt⟩ := exists_native_tangent_uniformity (F := E×E) (N := M×M)
  let S : ClosedSubmanifold E M (E×E) (M×M) := graphSubmanifold (id : M→M) contMDiff_id
  let Ω := twistedSymplectic w w
  have hS : IsLagrangianSubmanifold Ω S := diagonal_lagrangian w
  obtain ⟨B,hB,K,hK,D,hD,hIntersection⟩ :=
    repaired_nearby_lagrangian_intersections_9_7 S Ω v vt rfl hvt hH hS
  obtain ⟨A,hA,W,hW,hGraph⟩ := actual_graph_c1_transfer
    u hu ut hut v rfl vt hvt K hK B hB D hD
  refine ⟨A,hA,K,hK,W,hW,?_⟩
  intro f hf hNear
  let T : ClosedSubmanifold E M (E×E) (M×M) := graphSubmanifold (f : M→M) f.contMDiff
  have hT : IsLagrangianSubmanifold Ω T := (graph_lagrangian_iff w w f rfl).mp hf
  have hC1 : C1Near (E := E×E) (F := E) B K D T.inclusion S.inclusion :=
    hGraph f f.contMDiff hNear
  obtain ⟨x,hx,y,hy,hxy⟩ := hIntersection T hT hC1
  have hxf := actual_graph_diagonal_fixed (f : M→M) x hx.1 hx.2
  have hyf := actual_graph_diagonal_fixed (f : M→M) y hy.1 hy.2
  have hFirst : x.1 ≠ y.1 := by
    intro h
    apply hxy
    rw [hxf.2,hyf.2,h]
  exact ⟨x.1,y.1,hFirst,hxf.1,hyf.1⟩

#print axioms actual_graph_diagonal_fixed
#print axioms repaired_nearby_symplectomorphisms_fixed_points_9_6
end CannasHarness.Smooth.Ch09NearbySymplectomorphismFixedPointsRepaired

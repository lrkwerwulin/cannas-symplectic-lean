import CannasHarness.Chapter09NativeProductTangentPairing
import CannasHarness.Chapter09CompactEntourageControl
import CannasHarness.CodexAIGCWeinstein
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology UniformSpace Uniformity Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GraphC1Transfer
open Ch09CompactEntourageControl Ch09NativeProductTangentPairing

/-- True compact-uniform control of g(x,y) against g(x,x), with ONLY
the actual second point y allowed to move. Original topologies are checked. -/
theorem compact_pair_entourage {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (v : UniformSpace Z) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace Z))
    (g : X×X → Z) (hg : Continuous g) (K : Set X) (hK : IsCompact K)
    (B : Set (Z×Z)) (hB : B ∈ v.uniformity) :
    ∃ A ∈ u.uniformity, ∀ x ∈ K, ∀ y, (y,x) ∈ A → (g (x,y),g (x,x)) ∈ B := by
  let up : UniformSpace (X×X) := @instUniformSpaceProd X X u u
  have hup : up.toTopologicalSpace = (inferInstance : TopologicalSpace (X×X)) := by
    change @instTopologicalSpaceProd X X u.toTopologicalSpace u.toTopologicalSpace = _
    rw [hu]
  obtain ⟨P,hP,hPC⟩ := compact_map_entourage_compatible up hup v hv
    g univ isOpen_univ hg.continuousOn ((fun x : X => (x,x)) '' K)
    (hK.image (continuous_id.prodMk continuous_id)) (subset_univ _) B hB
  obtain ⟨A₁,hA₁,A₂,hA₂,hAP⟩ := @entourageProd_subset X X u u P hP
  refine ⟨A₂,hA₂,?_⟩
  intro x hx y hy
  have hpair : ((x,y),(x,x)) ∈ P := hAP ⟨refl_mem_uniformity hA₁,hy⟩
  exact (hPC (x,x) (mem_image_of_mem _ hx) (x,y) hpair).2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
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

/-- GENUINE original C1-nearness f~id implies effective original C1-nearness
of graph(f) to the true diagonal. Native product tangent coefficients and
actual graph derivative were proved, not supplied. The same compact tangent
K is retained and both original ambient compatible uniformities are honored. -/
theorem actual_graph_c1_transfer
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace TM) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TM))
    (v : UniformSpace (M×M)) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace (M×M)))
    (vt : UniformSpace TP) (hvt : vt.toTopologicalSpace = (inferInstance : TopologicalSpace TP))
    (K : Set TM) (hK : IsCompact K)
    (B : Set ((M×M)×(M×M))) (hB : B ∈ v.uniformity)
    (D : Set (TP×TP)) (hD : D ∈ vt.uniformity) :
    ∃ A ∈ u.uniformity, ∃ W ∈ ut.uniformity,
      ∀ f : M→M, ContMDiff IE IE ∞ f → C1Near (E := E) (F := E) A K W f id →
        C1Near (E := E×E) (F := E) B K D
          (Ch03GraphLagrangianComplete.graph f) (Ch03GraphLagrangianComplete.graph id) := by
  obtain ⟨A,hA,hAC⟩ := compact_pair_entourage u hu v hv (id : M×M→M×M) continuous_id
    univ isCompact_univ B hB
  obtain ⟨W,hW,hWC⟩ := compact_pair_entourage ut hut vt hvt pairTangent pairTangent_continuous
    K hK D hD
  refine ⟨A,hA,W,hW,?_⟩
  intro f hf hNear
  refine ⟨?_,?_⟩
  · intro p
    exact hAC p (mem_univ p) (f p) (hNear.1 p)
  · intro q hq
    rw [tangent_graph f hf q,tangent_graph id contMDiff_id q,tangentMap_id]
    have h := hNear.2 q hq
    rw [tangentMap_id] at h
    exact hWC q hq (tangentMap IE IE f q) h

#print axioms compact_pair_entourage
#print axioms actual_graph_c1_transfer
end CannasHarness.Smooth.Ch09GraphC1Transfer

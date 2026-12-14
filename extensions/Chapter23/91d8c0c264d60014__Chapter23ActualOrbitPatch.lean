import CannasHarness.Chapter23ActualNonfreeOrbitGraph

/-! Actual local orbit charts on the existing orbit-subspace topology.
A single exact graph at the original point supplies the model space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "b" => chartAt E p
local notation "R" => rangeAt (orbitCoord ψ p) (chartAt D (1:G) 1)
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))

structure ActualOrbitPatch (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1)) where
  W : Set M
  openW : IsOpen W
  center : p ∈ W
  ambientSource : W ⊆ (chartAt E p).source
  exactGraph : chartAt E p '' (W ∩ ψ.orbit p) = graphCoords ψ p H '' H.V

def exactOrbitPatch [CompactSpace G] [T2Space M] [LieGroup 𝓘(ℝ,D) ∞ G] :
    ActualOrbitPatch ψ p H :=
  let h := actualOrbit_representedByGraph ψ p H
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2.1,h.choose_spec.2.2.2⟩

variable (B : ActualOrbitPatch ψ p H)

def orbitReadout (y : M) : R := (H.targetLinear (b y)).1

def orbitGraphPoint (r : R) : M := (b).symm (graphCoords ψ p H r)

theorem orbitGraphPoint_mem (r : R) (hr : r ∈ H.V) :
    orbitGraphPoint ψ p H r ∈ B.W ∩ ψ.orbit p := by
  obtain ⟨y,hy,he⟩ : graphCoords ψ p H r ∈ b '' (B.W ∩ ψ.orbit p) :=
    B.exactGraph.symm ▸ mem_image_of_mem _ hr
  rw [orbitGraphPoint,← he,(b).left_inv (B.ambientSource hy.1)]
  exact hy

include B in
theorem orbitGraphCoords_mem_chart_target (r : R) (hr : r ∈ H.V) :
    graphCoords ψ p H r ∈ (b).target := by
  obtain ⟨y,hy,he⟩ : graphCoords ψ p H r ∈ b '' (B.W ∩ ψ.orbit p) :=
    B.exactGraph.symm ▸ mem_image_of_mem _ hr
  exact he ▸ (b).map_source (B.ambientSource hy.1)

include B in
theorem orbitReadout_graphPoint (r : R) (hr : r ∈ H.V) :
    orbitReadout ψ p H (orbitGraphPoint ψ p H r) = r := by
  unfold orbitReadout orbitGraphPoint
  rw [(b).right_inv (orbitGraphCoords_mem_chart_target ψ p H B r hr)]
  exact graphCoords_readout ψ p H r

theorem orbitReadout_mem (y : M) (hy : y ∈ B.W ∩ ψ.orbit p) :
    orbitReadout ψ p H y ∈ H.V := by
  obtain ⟨r,hr,he⟩ : b y ∈ graphCoords ψ p H '' H.V :=
    B.exactGraph ▸ mem_image_of_mem _ hy
  unfold orbitReadout
  rw [← he,graphCoords_readout]
  exact hr

theorem orbitGraphPoint_readout (y : M) (hy : y ∈ B.W ∩ ψ.orbit p) :
    orbitGraphPoint ψ p H (orbitReadout ψ p H y) = y := by
  obtain ⟨r,hr,he⟩ : b y ∈ graphCoords ψ p H '' H.V :=
    B.exactGraph ▸ mem_image_of_mem _ hy
  have h : orbitReadout ψ p H y = r := by
    unfold orbitReadout
    rw [← he,graphCoords_readout]
  unfold orbitGraphPoint
  rw [h,he,(b).left_inv (B.ambientSource hy.1)]

def orbitBasePoint : ψ.orbit p := ⟨p,⟨1,ψ.one p⟩⟩

def orbitGraphLift (r : R) : ψ.orbit p := by
  classical
  exact if hr : r ∈ H.V then ⟨orbitGraphPoint ψ p H r,(orbitGraphPoint_mem ψ p H B r hr).2⟩
    else orbitBasePoint ψ p

theorem orbitGraphLift_val {r : R} (hr : r ∈ H.V) :
    (orbitGraphLift ψ p H B r).val = orbitGraphPoint ψ p H r := by
  simp only [orbitGraphLift,dif_pos hr]

def orbitBaseChart : OpenPartialHomeomorph (ψ.orbit p) R where
  toFun := fun y => orbitReadout ψ p H y.val
  invFun := orbitGraphLift ψ p H B
  source := Subtype.val ⁻¹' B.W
  target := H.V
  map_source' := fun y hy => orbitReadout_mem ψ p H B y.val ⟨hy,y.property⟩
  map_target' := fun r hr => by
    change (orbitGraphLift ψ p H B r).val ∈ B.W
    rw [orbitGraphLift_val ψ p H B hr]
    exact (orbitGraphPoint_mem ψ p H B r hr).1
  left_inv' := fun y hy => Subtype.ext <| (orbitGraphLift_val ψ p H B
    (orbitReadout_mem ψ p H B y.val ⟨hy,y.property⟩)).trans
      (orbitGraphPoint_readout ψ p H B y.val ⟨hy,y.property⟩)
  right_inv' := fun r hr => by
    rw [orbitGraphLift_val ψ p H B hr]
    exact orbitReadout_graphPoint ψ p H B r hr
  open_source := B.openW.preimage continuous_subtype_val
  open_target := H.openV
  continuousOn_toFun := by
    apply (continuous_fst.comp H.targetLinear.continuous).comp_continuousOn
    exact (b).continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hy => B.ambientSource hy)
  continuousOn_invFun := by
    apply (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr
    apply ((b).symm.continuousOn.comp (graphCoords_smooth ψ p H).continuousOn
      (orbitGraphCoords_mem_chart_target ψ p H B)).congr
    exact fun _ hr => orbitGraphLift_val ψ p H B hr

variable [IsManifold 𝓘(ℝ,E) ∞ M]

include B in
theorem orbitReadout_smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,R) ∞
    (orbitReadout ψ p H) B.W := by
  have hb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b (b).source := contMDiffOn_chart
  have hL : ContDiff ℝ ∞ (fun y : E => (H.targetLinear y).1) :=
    H.targetLinear.toContinuousLinearMap.contDiff.fst
  exact (hL.contMDiff.comp_contMDiffOn hb).mono B.ambientSource

include B in
theorem orbitGraphPoint_smooth : ContMDiffOn 𝓘(ℝ,R) 𝓘(ℝ,E) ∞
    (orbitGraphPoint ψ p H) H.V := by
  have hb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (b).symm (b).target := contMDiffOn_chart_symm
  exact hb.comp (graphCoords_smooth ψ p H).contMDiffOn (orbitGraphCoords_mem_chart_target ψ p H B)

#print axioms exactOrbitPatch
#print axioms orbitGraphPoint_mem
#print axioms orbitBaseChart
#print axioms orbitReadout_smooth
#print axioms orbitGraphPoint_smooth
end CannasHarness.Smooth.Ch23ActualOrbit

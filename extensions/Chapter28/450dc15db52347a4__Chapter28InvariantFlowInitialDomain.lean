import CannasHarness.Chapter28ActualTubeCompactControls

/-! A TRUE G-invariant open common initial domain controls BOTH actual
cutoff-flow trajectories and ALL their original G transforms for an
entire buffered clock. Invariance of the auxiliary cutoff is NOT used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28InvariantFlowInitialDomain
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28ActualTubeCompactControls
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (T : ActualTopologicalAssociatedTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => TubeQuotient T
local instance quotientCharts : ChartedSpace E Q := tubeChartedSpace T
local instance quotientManifold : IsManifold IE ∞ Q := tube_isManifold T

omit [IsManifold IE ∞ M] in
/-- An ACTUAL buffered agreement set and ACTUAL fixed zero-orbit flow
construct a single invariant open initial domain. Every transformed
trajectory stays in the unchanged agreement set for every buffered time. -/
theorem exists_invariant_common_initial_domain
    (phi : Isotopy E Q) (B : Set (ℝ×Q)) (hB : IsOpen B)
    (hStrip : Icc (-(1/2) : ℝ) (3/2)×ˢzeroOrbit T ⊆ B)
    (hFix : ∀ q∈zeroOrbit T,∀ t : ℝ,phi.atTime t q=q) :
    ∃ V : Set Q, IsOpen V ∧ zeroOrbit T ⊆ V ∧
      (∀ (a : G) (q : Q),quotientAction T a q∈V ↔ q∈V) ∧
      ∀ q∈V,∀ t∈Icc (-(1/2) : ℝ) (3/2),∀ a : G,
        (t,quotientAction T a (phi.atTime t q))∈B := by
  let K : Set (ℝ×G) := Icc (-(1/2) : ℝ) (3/2)×ˢuniv
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  let F : (ℝ×G)×Q → ℝ×Q := fun z ↦ (z.1.1,quotientAction T z.1.2 (phi.atTime z.1.1 z.2))
  have hFlow : Continuous (fun z : (ℝ×G)×Q ↦ phi.atTime z.1.1 z.2) :=
    phi.smooth.continuous.comp (continuous_snd.prodMk continuous_fst.fst)
  have hF : Continuous F := continuous_fst.fst.prodMk
    ((quotientAction_smooth T).continuous.comp (continuous_fst.snd.prodMk hFlow))
  let V0 := compactParameterCore K F B
  have hV0 : IsOpen V0 := compactParameterCore_open K hK F hF B hB
  have hZV0 : zeroOrbit T ⊆ V0 := by
    intro q hq a ha
    change (a.1,quotientAction T a.2 (phi.atTime a.1 q))∈B
    rw [hFix q hq a.1]
    exact hStrip ⟨ha.1,actualZeroOrbit_invariant T a.2 q hq⟩
  letI : MulAction G Q := quotientMulAction T
  have hCont : Continuous (fun z : G×Q ↦ z.1•z.2) := (quotientAction_smooth T).continuous
  let V := invariantCore (G := G) V0
  refine ⟨V,isOpen_invariantCore hCont hV0,?_,?_,?_⟩
  · intro q hq a
    exact hZV0 (actualZeroOrbit_invariant T a q hq)
  · intro a q
    exact smul_mem_invariantCore_iff V0 a q
  · intro q hq t ht a
    have hq0 : q∈V0 := invariantCore_subset (G := G) V0 hq
    exact hq0 (t,a) ⟨ht,mem_univ a⟩

end CannasHarness.Chapter28InvariantFlowInitialDomain

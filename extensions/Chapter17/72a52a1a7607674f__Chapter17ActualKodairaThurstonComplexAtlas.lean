import CannasHarness.Chapter17ActualKodairaThurstonComplexDeck
import CannasHarness.Chapter17ActualKodairaThurstonCover
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The analytically compatible charts on the native orbit quotient of the
actual printed group. Every transition is locally one of its genuine
complex-affine deck maps, not a hypothetical chart change. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

/-- This uses the topology of the original orbit quotient already present
in the covering; no new quotient or replacement topology is constructed. -/
def ktComplexChart (x : Phase) : OpenPartialHomeomorph ActualKTQuotient KTComplex :=
  (ktCubeBranch x).symm.transHomeomorph ktComplexHomeomorph

@[simp] theorem ktComplexChart_source (x : Phase) :
    (ktComplexChart x).source = ktProjection '' ktLocalCube x := rfl

@[simp] theorem ktComplexChart_target (x : Phase) :
    (ktComplexChart x).target = ktRealCoordinates ⁻¹' ktLocalCube x := rfl

theorem ktComplexChart_apply (x : Phase) (q : ActualKTQuotient) :
    ktComplexChart x q = ktComplexCoordinates ((ktCubeBranch x).symm q) := rfl

theorem ktComplexChart_symm_apply (x : Phase) (w : KTComplex) :
    (ktComplexChart x).symm w = ktProjection (ktRealCoordinates w) := rfl

/-- The chosen chart sends the actual complex covering projection to the identity on its window. -/
theorem ktComplexChart_projection_on_target (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ktComplexChart x (ktProjection (ktRealCoordinates w)) = w :=
  (ktComplexChart x).right_inv hw

def ktComplexTransition (x y : Phase) : OpenPartialHomeomorph KTComplex KTComplex :=
  (ktComplexChart x).symm.trans (ktComplexChart y)

/-- A genuine neighborhood of each overlap point has a single constant
element of the original permutation group as its chart-transition label.
This uses uniqueness of the second chart's actual lift. -/
theorem ktComplexTransition_locally_actualDeck (x y : Phase) (w : KTComplex)
    (hw : w ∈ (ktComplexTransition x y).source) :
    ∃ γ : PrintedGamma, ∃ U : Set KTComplex, IsOpen U ∧ w ∈ U ∧
      U ⊆ (ktComplexTransition x y).source ∧
      EqOn (ktComplexTransition x y) (ktComplexDeck (printedGammaCoordinates.symm γ)) U := by
  have secondSource (t : KTComplex) (ht : t ∈ (ktComplexTransition x y).source) :
      ktProjection (ktRealCoordinates t) ∈ (ktCubeBranch y).target := by
    rw [ktComplexTransition,OpenPartialHomeomorph.trans_source] at ht
    exact ht.2
  have hy := secondSource w hw
  let p := ktRealCoordinates w
  let q := (ktCubeBranch y).symm (ktProjection p)
  have hpq : ktProjection q = ktProjection p := (ktCubeBranch y).right_inv hy
  have hq : q ∈ ktLocalCube y := (ktCubeBranch y).symm.map_source hy
  obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul p q).1 hpq.symm
  let U := (ktComplexTransition x y).source ∩
    (fun t : KTComplex => γ • ktRealCoordinates t) ⁻¹' ktLocalCube y
  have hU : IsOpen U := (ktComplexTransition x y).open_source.inter
    ((ktLocalCube_isOpen y).preimage ((continuous_const_smul γ).comp (ktRealCoordinates_realContDiff ∞).continuous))
  have hwU : w ∈ U := ⟨hw,show γ • p ∈ ktLocalCube y by rw [hγ]; exact hq⟩
  refine ⟨γ,U,hU,hwU,inter_subset_left,?_⟩
  intro t ht
  have hty := secondSource t ht.1
  let u := (ktCubeBranch y).symm (ktProjection (ktRealCoordinates t))
  have hu : u ∈ ktLocalCube y := (ktCubeBranch y).symm.map_source hty
  have hπu : ktProjection u = ktProjection (ktRealCoordinates t) := (ktCubeBranch y).right_inv hty
  have h_eq : u = γ • ktRealCoordinates t :=
    ktProjection_injOn_cube y hu ht.2 (hπu.trans (ktProjection_smul γ _).symm)
  change ktComplexCoordinates u = ktComplexDeck (printedGammaCoordinates.symm γ) t
  rw [h_eq,actual_gamma_smul_readout,ktComplexCoordinates_affineDeck,ktComplexCoordinates_rightInverse t]

/-- Arbitrary overlaps are complex analytic, including intersections with
several sheets: a constant label is needed only near each point. -/
theorem ktComplexTransition_contDiffOn (x y : Phase) (n : ℕ∞ω) :
    ContDiffOn ℂ n (ktComplexTransition x y) (ktComplexTransition x y).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro w hw
  obtain ⟨γ,U,hU,hwU,_,h⟩ := ktComplexTransition_locally_actualDeck x y w hw
  exact ⟨U,hU,hwU,(ktComplexDeck_contDiff (printedGammaCoordinates.symm γ) n).contDiffOn.congr
    (fun _ ht => h ht.2)⟩

/-- The derivative here is of the literal chart overlap, with the local
deck label providing its exact genuine complex-linear map. -/
theorem ktComplexTransition_hasFDerivAt (x y : Phase) (w : KTComplex)
    (hw : w ∈ (ktComplexTransition x y).source) :
    ∃ γ : PrintedGamma, HasFDerivAt (ktComplexTransition x y)
      (ktComplexDeckLinear (printedGammaCoordinates.symm γ)) w := by
  obtain ⟨γ,U,hU,hwU,_,he⟩ := ktComplexTransition_locally_actualDeck x y w hw
  refine ⟨γ,(ktComplexDeck_hasFDerivAt (printedGammaCoordinates.symm γ) w).congr_of_eventuallyEq ?_⟩
  have hEv : ∀ᶠ t in 𝓝 w, t ∈ U := hU.mem_nhds hwU
  exact hEv.mono fun _ h => he h

private def ktSelectedComplexLift (q : ActualKTQuotient) : Phase :=
  Classical.choose (ktProjection_isOpenQuotientMap.surjective q)

private theorem ktSelectedComplexLift_proj (q : ActualKTQuotient) :
    ktProjection (ktSelectedComplexLift q) = q :=
  Classical.choose_spec (ktProjection_isOpenQuotientMap.surjective q)

/-- Native complex charted space on the precise original orbit quotient. -/
instance ktActualComplexChartedSpace : ChartedSpace KTComplex ActualKTQuotient where
  atlas := range ktComplexChart
  chartAt q := ktComplexChart (ktSelectedComplexLift q)
  mem_chart_source q := ⟨ktSelectedComplexLift q,ktLocalCube_self _,ktSelectedComplexLift_proj q⟩
  chart_mem_atlas q := ⟨ktSelectedComplexLift q,rfl⟩

/-- The atlas has the ordinary complex analytic groupoid over ℂ².
This proves the original complex-structure statement, not the
separate Kähler obstruction or any cohomology assertion. -/
instance ktActualComplexManifold : IsManifold (𝓘(ℂ, KTComplex)) ω ActualKTQuotient := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,ktComplexTransition] using
    ktComplexTransition_contDiffOn x y ω

#print axioms ktComplexChart_projection_on_target
#print axioms ktComplexTransition_locally_actualDeck
#print axioms ktComplexTransition_contDiffOn
#print axioms ktComplexTransition_hasFDerivAt
#print axioms ktActualComplexChartedSpace
#print axioms ktActualComplexManifold

end CannasHarness.Ch17ActualKodairaThurston

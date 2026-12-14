import CannasHarness.Chapter17ActualKodairaThurstonComplexAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Restriction of the very same actual complex atlas to real scalars,
and the actual projection smoothness/local inverse, not a new quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

noncomputable section
open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTRealAtlasModel := 𝓘(ℝ,KTComplex)
abbrev KTRealPhaseModel := 𝓘(ℝ,Phase)
abbrev KTRealScalarModel := 𝓘(ℝ,ℝ)

/-- No topology or atlas change: only restrict the differentiability
criterion for the original genuine complex transitions to real scalars. -/
instance ktActualRealManifold : IsManifold KTRealAtlasModel ω ActualKTQuotient := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,ktComplexTransition] using
    (ktComplexTransition_contDiffOn x y ω).restrict_scalars ℝ

theorem ktComplexChart_mem_realAtlas (x : Phase) :
    ktComplexChart x ∈ maximalAtlas KTRealAtlasModel ω ActualKTQuotient :=
  subset_maximalAtlas (I := KTRealAtlasModel) (n := ω) ⟨x,rfl⟩

theorem ktActualRealChart_contMDiffAt (x : Phase) {q : ActualKTQuotient}
    (hq : q ∈ (ktComplexChart x).source) :
    ContMDiffAt KTRealAtlasModel KTRealAtlasModel ω (ktComplexChart x) q :=
  contMDiffAt_of_mem_maximalAtlas (ktComplexChart_mem_realAtlas x) hq

theorem ktActualRealChart_symm_contMDiffAt (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ContMDiffAt KTRealAtlasModel KTRealAtlasModel ω (ktComplexChart x).symm w :=
  contMDiffAt_symm_of_mem_maximalAtlas (ktComplexChart_mem_realAtlas x) hw

theorem ktActualProjection_contMDiff : ContMDiff KTRealPhaseModel KTRealAtlasModel ω ktProjection := by
  intro z
  have hz : ktComplexCoordinates z ∈ (ktComplexChart z).target := by
    rw [ktComplexChart_target]
    change ktRealCoordinates (ktComplexCoordinates z) ∈ ktLocalCube z
    rw [ktComplexCoordinates_leftInverse z]
    exact ktLocalCube_self z
  have hm := (ktActualRealChart_symm_contMDiffAt z hz).comp z
    (ktComplexCoordinates_realContDiff ω).contMDiff.contMDiffAt
  have he : (ktComplexChart z).symm ∘ ktComplexCoordinates = ktProjection := by
    funext t
    change (ktComplexChart z).symm (ktComplexCoordinates t) = ktProjection t
    rw [ktComplexChart_symm_apply,ktComplexCoordinates_leftInverse t]
  rw [he] at hm
  exact hm

/-- On the original chart source, recover the genuine real lift in its cube. -/
def ktActualLiftedCoordinate (x : Phase) : ActualKTQuotient → Phase :=
  ktRealCoordinates ∘ ktComplexChart x

theorem ktActualLiftedCoordinate_contMDiffAt (x : Phase) {q : ActualKTQuotient}
    (hq : q ∈ (ktComplexChart x).source) :
    ContMDiffAt KTRealAtlasModel KTRealPhaseModel ω (ktActualLiftedCoordinate x) q :=
  (ktRealCoordinates_realContDiff ω).contMDiff.contMDiffAt.comp q (ktActualRealChart_contMDiffAt x hq)

theorem ktActualLiftedCoordinate_projects (x : Phase) {q : ActualKTQuotient}
    (hq : q ∈ (ktComplexChart x).source) :
    ktProjection (ktActualLiftedCoordinate x q) = q :=
  (ktComplexChart_symm_apply x (ktComplexChart x q)).symm.trans ((ktComplexChart x).left_inv hq)

theorem ktActualLiftedCoordinate_of_projection (x : Phase) {z : Phase} (hz : z ∈ ktLocalCube x) :
    ktActualLiftedCoordinate x (ktProjection z) = z := by
  have hw : ktComplexCoordinates z ∈ (ktComplexChart x).target := by
    rw [ktComplexChart_target]
    change ktRealCoordinates (ktComplexCoordinates z) ∈ ktLocalCube x
    rwa [ktComplexCoordinates_leftInverse z]
  have hc := ktComplexChart_projection_on_target x hw
  rw [ktComplexCoordinates_leftInverse z] at hc
  exact (congrArg ktRealCoordinates hc).trans (ktComplexCoordinates_leftInverse z)

theorem ktActualLiftedCoordinate_comp_projection_eventuallyEq (z : Phase) :
    ktActualLiftedCoordinate z ∘ ktProjection =ᶠ[𝓝 z] id := by
  have h : ∀ᶠ t in 𝓝 z, t ∈ ktLocalCube z := (ktLocalCube_isOpen z).mem_nhds (ktLocalCube_self z)
  exact h.mono fun t ht => ktActualLiftedCoordinate_of_projection z ht

#print axioms ktActualRealManifold
#print axioms ktActualRealChart_contMDiffAt
#print axioms ktActualProjection_contMDiff
#print axioms ktActualLiftedCoordinate_projects
#print axioms ktActualLiftedCoordinate_comp_projection_eventuallyEq

end CannasHarness.Ch17ActualKodairaThurston

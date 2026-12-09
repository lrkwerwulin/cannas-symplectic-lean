import CannasHarness.CodexAIGCUnnumbered27CP1Rotation
import CannasHarness.CodexAIGCUnnumbered16ProjectiveFSDescent
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! §27.3 p.180 b003: gluing the two charts of the actual diagonal
rotation to a genuine smooth action. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts
local notation "X" => Ch15Chart 1
local notation "P" => CP 1
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "I" => 𝓘(ℝ, X)
local notation "J" => 𝓘(ℝ, C)

private theorem affine_memAtlas (i : Fin 2) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem fromAffine_contMDiff (i : Fin 2) : ContMDiff I I ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (affine_memAtlas i))

private theorem chartRule_smoothAt (i : Fin 2) (g : Circle) (p : P)
    (hp : p ∈ affineDomain i) (m : Circle → ℂ)
    (hm : ContMDiff J 𝓘(ℝ,ℂ) ∞ m)
    (hr : ∀ q z, diagonalRotation q (fromAffine i z) = fromAffine i (m q • z)) :
    ContMDiffAt ((J).prod I) I ∞ (fun gp : Circle × P => diagonalRotation gp.1 gp.2) (g,p) := by
  have hchart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (affine_memAtlas i) hp
  have h₁ := hm.contMDiffAt.comp (g,p) (contMDiff_fst.contMDiffAt :
    ContMDiffAt ((J).prod I) J ∞ (@Prod.fst Circle P) (g,p))
  have h₂ := hchart.comp (g,p) (contMDiff_snd.contMDiffAt :
    ContMDiffAt ((J).prod I) I ∞ (@Prod.snd Circle P) (g,p))
  have hs : ContMDiff 𝓘(ℝ,ℂ × X) I ∞ (fun v : ℂ × X => v.1 • v.2) :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff
  have hh : ContMDiffAt ((J).prod I) I ∞
      (fun gp : Circle × P => fromAffine i (m gp.1 • affineCoordinates i gp.2)) (g,p) :=
    (fromAffine_contMDiff i).contMDiffAt.comp (g,p)
      (hs.contMDiffAt.comp (g,p) (h₁.prodMk_space h₂))
  apply hh.congr_of_eventuallyEq
  have hU : IsOpen (affineDomain i) := (affinePartialHomeomorph i).open_source
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
  change q.2 ∈ affineDomain i at hq
  rw [← hr, fromAffine_affineCoordinates i q.2 hq]

/-- The literal homogeneous action is globally smooth, with no single
chart dividing by a potentially zero coordinate. -/
theorem diagonalRotation_contMDiff :
    ContMDiff ((J).prod I) I ∞ (fun gp : Circle × P => diagonalRotation gp.1 gp.2) := by
  rintro ⟨g,p⟩
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
  have hcoe : ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  fin_cases i
  · exact chartRule_smoothAt 0 g p hi (fun z => (z : ℂ)) hcoe diagonalRotation_fromAffine_zero
  · exact chartRule_smoothAt 1 g p hi (fun z => (↑z⁻¹ : ℂ))
      (hcoe.comp (contMDiff_inv J ∞)) diagonalRotation_fromAffine_one

/-- Actual globally smooth diagonal circle action on CP¹. -/
def diagonalSmoothAction : SmoothAction C Circle X P :=
  ⟨diagonalRotation, diagonalRotation_one, diagonalRotation_mul, diagonalRotation_contMDiff⟩

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_contMDiff
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalSmoothAction

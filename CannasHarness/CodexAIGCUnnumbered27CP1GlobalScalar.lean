import CannasHarness.CodexAIGCUnnumbered27CP1LocalMoment
import CannasHarness.CodexAIGCUnnumbered27CP1OppositeMoment
import CannasHarness.CodexAIGCUnnumbered27CP1Rotation

/-! §27.3 p.180 b003: the actual scalar is smooth across both affine
charts and invariant under the actual diagonal circle action. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts
local notation "X" => Ch15Chart 1
local notation "P" => CP 1
local notation "I" => 𝓘(ℝ, X)

private def radiusSquared (z : X) : ℝ := (z 0).re^2 + (z 0).im^2

private theorem radiusSmooth : ContDiff ℝ ∞ radiusSquared := by
  let P₀ : X →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1) : X →L[ℂ] ℂ).restrictScalars ℝ
  exact ((Complex.reCLM.comp P₀).contDiff.pow 2).add ((Complex.imCLM.comp P₀).contDiff.pow 2)

private theorem denom_ne (z : X) : 1 + radiusSquared z ≠ 0 := by
  unfold radiusSquared
  nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im]

/-- Moment scalar is smooth on each native full affine parametrization. -/
theorem scalarMomentComponent_contDiff_fromAffine (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : X => scalarMomentComponent (fromAffine i z)) := by
  have hd : ContDiff ℝ ∞ (fun z : X => 1 + radiusSquared z) :=
    contDiff_const.add radiusSmooth
  have hscale : ContDiff ℝ ∞ (fun _ : X => -(1/2 : ℝ)) := contDiff_const
  fin_cases i
  · have heq : (fun z : X => scalarMomentComponent (fromAffine (0 : Fin 2) z)) =
        fun z => -(1/2 : ℝ) * (radiusSquared z / (1 + radiusSquared z)) :=
        funext scalarMomentComponent_affine
    erw [heq]
    exact hscale.mul (radiusSmooth.div hd denom_ne)
  · have heq : (fun z : X => scalarMomentComponent (fromAffine (1 : Fin 2) z)) =
        fun z => -(1/2 : ℝ) * (1 / (1 + radiusSquared z)) :=
        funext scalarMomentComponent_oppositeAffine
    erw [heq]
    exact hscale.mul (contDiff_const.div hd denom_ne)

/-- Global smoothness follows from the actual chart cover. -/
theorem scalarMomentComponent_contMDiff :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ scalarMomentComponent := by
  intro p
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  have hAtlas : affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hchart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas hAtlas hi
  have hloc :=
    ((scalarMomentComponent_contDiff_fromAffine i).contMDiff.contMDiffAt).comp p hchart
  apply hloc.congr_of_eventuallyEq
  have hU : IsOpen (affineDomain i) := (affinePartialHomeomorph i).open_source
  filter_upwards [hU.mem_nhds hi] with y hy
  change scalarMomentComponent y = scalarMomentComponent (fromAffine i (affineCoordinates i y))
  rw [fromAffine_affineCoordinates i y hy]

private theorem radius_rotation (g : Circle) (z : X) :
    radiusSquared ((g : ℂ) • z) = radiusSquared z := by
  have hnorm : ‖(g : ℂ) * z 0‖ = ‖z 0‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  have he (w : X) : radiusSquared w = ‖w 0‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [radiusSquared, pow_two]
  rw [he, he]
  change ‖(g : ℂ) * z 0‖^2 = ‖z 0‖^2
  rw [hnorm]

/-- For the abelian action the scalar equivariance is literal invariance. -/
theorem scalarMomentComponent_rotation_invariant (g : Circle) (p : P) :
    scalarMomentComponent (diagonalRotation g p) = scalarMomentComponent p := by
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have hp : fromAffine i z = p := fromAffine_affineCoordinates i p hi
  rw [← hp]
  fin_cases i
  · erw [diagonalRotation_fromAffine_zero, scalarMomentComponent_affine, scalarMomentComponent_affine]
    change -(1/2 : ℝ) * (radiusSquared ((g : ℂ) • z) / (1 + radiusSquared ((g : ℂ) • z))) =
      -(1/2 : ℝ) * (radiusSquared z / (1 + radiusSquared z))
    rw [radius_rotation]
  · erw [diagonalRotation_fromAffine_one, scalarMomentComponent_oppositeAffine,
      scalarMomentComponent_oppositeAffine]
    change -(1/2 : ℝ) * (1 / (1 + radiusSquared ((↑g⁻¹ : ℂ) • z))) =
      -(1/2 : ℝ) * (1 / (1 + radiusSquared z))
    rw [radius_rotation g⁻¹]

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_contDiff_fromAffine
#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_contMDiff
#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_rotation_invariant

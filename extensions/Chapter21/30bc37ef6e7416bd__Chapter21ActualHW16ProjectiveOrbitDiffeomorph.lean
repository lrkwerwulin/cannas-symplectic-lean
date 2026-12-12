import CannasHarness.Chapter21ActualHW16ProjectiveSpectralRatios
import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeGluing
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The explicit projective homeomorphism is a genuine diffeomorphism for the
usual quotient affine atlas and the independently verified native orbit atlas.
Smoothness in the inverse direction uses the actual ambient matrix ratios. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
local notation "P" => Projectivization ℂ V
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

abbrev hw16OneOutlierBase (i₀ : ι) (a b : ℝ) :=
  hw16RealDiagonal (hw16OneOutlier i₀ a b)

abbrev hw16OneOutlierNativeOrbit (i₀ : ι) (a b : ℝ) :=
  MulAction.orbit U (hw16OneOutlierBase i₀ a b)

theorem hw16ProjectiveOneOutlierHomeomorph_rep (i₀ : ι) (a b : ℝ) (hab : a ≠ b) (p : P) :
    (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab p : H) =
      hw16OneOutlierAffineProjection a b p.rep := by
  change (hw16ProjectiveOneOutlierMap i₀ a b hab p : H) = _
  conv_lhs => rw [← Projectivization.mk_rep p]
  exact hw16ProjectiveOneOutlierMap_mk i₀ a b hab _ _

private theorem hw16ProjectiveOneOutlierHomeomorph_denominator
    (i₀ i : ι) (a b : ℝ) (hab : a ≠ b) (p : P) (hp : p ∈ hw16ProjectivePivot i) :
    hw16ProjectiveSpectralDenominator i b (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab p : H) ≠ 0 := by
  rw [hw16ProjectiveOneOutlierHomeomorph_rep]
  exact hw16ProjectiveSpectralDenominator_affine_ne_zero i a b hab p.rep p.rep_nonzero hp

private theorem hw16ProjectiveOneOutlierHomeomorph_read
    (i₀ i : ι) (a b : ℝ) (hab : a ≠ b) (p : P) (hp : p ∈ hw16ProjectivePivot i) :
    hw16ProjectiveSpectralRead i₀ i b (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab p : H) =
      hw16ProjectiveAffineCoordinate i₀ i p := by
  rw [hw16ProjectiveOneOutlierHomeomorph_rep,hw16ProjectiveSpectralRead_affine i₀ i a b hab
    p.rep p.rep_nonzero hp]
  conv_rhs => rw [← Projectivization.mk_rep p]
  exact (hw16ProjectiveAffineCoordinate_mk i₀ i _ _).symm

theorem hw16ProjectiveOneOutlierHomeomorph_contMDiff (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    letI := hw16ProjectiveAffineChartedSpace i₀
    letI := hw16OrbitNativeChartedSpace (hw16OneOutlierBase i₀ a b)
    ContMDiff (𝓘(ℝ,hw16ProjectiveModel i₀))
      (𝓘(ℝ,hw16LiftableOrbitVelocities (hw16OneOutlierBase i₀ a b))) ∞
      (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab) := by
  let ξ := hw16OneOutlierBase i₀ a b
  let f := homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab
  letI := hw16ProjectiveAffineChartedSpace i₀
  letI := hw16ProjectiveAffine_isManifold i₀
  letI := hw16OrbitNativeChartedSpace ξ
  letI := homework16_3_actual_orbit_isManifold ξ
  apply contMDiff_iff.mpr
  refine ⟨f.continuous,?_⟩
  intro p y
  let i := Classical.choose (hw16ProjectivePivot_exists p)
  let e := hw16ProjectiveAffineChart i₀ i
  let e' := hw16OrbitNativeChart ξ y
  have he : extChartAt 𝓘(ℝ,hw16ProjectiveModel i₀) p = e.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
    rfl
  have he' : extChartAt 𝓘(ℝ,hw16LiftableOrbitVelocities ξ) y = e'.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
    rfl
  rw [he,he']
  let S : Set (hw16ProjectiveModel i₀) := e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)
  change ContDiffOn ℝ ∞ (fun v => e' (f (e.symm v))) S
  let g : hw16ProjectiveModel i₀ → H := fun v =>
    hw16OneOutlierAffineProjection a b (hw16ProjectiveAffineVector i₀ i v)
  have hF (v : hw16ProjectiveModel i₀) : (f (e.symm v) : H) = g v := rfl
  let C := hw16OrbitSelectedPatch ξ y
  let L := (hw16OrbitNativeModelTransport ξ y).symm.toContinuousLinearMap
  have hg : ContDiffOn ℝ ∞ g S :=
    (hw16OneOutlierAffineProjection_smoothOffZero a b).comp
      (hw16ProjectiveAffineVector_smooth i₀ i).contDiffOn
      (fun v _ => hw16ProjectiveAffineVector_ne_zero i₀ i v)
  have htarget : Set.MapsTo g S C.slice.chart.target := by
    intro v hv
    rw [← hF v]
    exact (hw16OrbitNativeChart_source_iff ξ y (f (e.symm v))).mp hv.2
  apply (L.contDiff.comp_contDiffOn (C.coordinateInverse_smooth.comp hg htarget)).congr
  intro v _
  change hw16OrbitNativeChart ξ y (f (e.symm v)) = L (C.coordinateInverse (g v))
  rw [hw16OrbitNativeChart_apply,hF v]
  rfl

theorem hw16ProjectiveOneOutlierHomeomorph_symm_contMDiff (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    letI := hw16ProjectiveAffineChartedSpace i₀
    letI := hw16OrbitNativeChartedSpace (hw16OneOutlierBase i₀ a b)
    ContMDiff (𝓘(ℝ,hw16LiftableOrbitVelocities (hw16OneOutlierBase i₀ a b)))
      (𝓘(ℝ,hw16ProjectiveModel i₀)) ∞
      (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab).symm := by
  let ξ := hw16OneOutlierBase i₀ a b
  let f := homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab
  letI := hw16ProjectiveAffineChartedSpace i₀
  letI := hw16ProjectiveAffine_isManifold i₀
  letI := hw16OrbitNativeChartedSpace ξ
  letI := homework16_3_actual_orbit_isManifold ξ
  apply contMDiff_iff.mpr
  refine ⟨f.symm.continuous,?_⟩
  intro y p
  let i := Classical.choose (hw16ProjectivePivot_exists p)
  let e := hw16OrbitNativeChart ξ y
  let e' := hw16ProjectiveAffineChart i₀ i
  have he : extChartAt 𝓘(ℝ,hw16LiftableOrbitVelocities ξ) y = e.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
    rfl
  have he' : extChartAt 𝓘(ℝ,hw16ProjectiveModel i₀) p = e'.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
    rfl
  rw [he,he']
  let S : Set (hw16LiftableOrbitVelocities ξ) := e.target ∩ e.symm ⁻¹' (f.symm ⁻¹' e'.source)
  change ContDiffOn ℝ ∞ (fun v => e' (f.symm (e.symm v))) S
  let g := hw16OrbitNativeAmbientCoordinates ξ y
  have hg : ContDiffOn ℝ ∞ g S :=
    (hw16OrbitNativeAmbientCoordinates_smooth ξ y).mono Set.inter_subset_left
  have hF (v : hw16LiftableOrbitVelocities ξ) : (f (f.symm (e.symm v)) : H) = g v :=
    congrArg (fun z : hw16OneOutlierNativeOrbit i₀ a b => (z:H)) (f.apply_symm_apply (e.symm v))
  have hsource : Set.MapsTo g S {η | hw16ProjectiveSpectralDenominator i b η ≠ 0} := by
    intro v hv
    change hw16ProjectiveSpectralDenominator i b (g v) ≠ 0
    rw [← hF v]
    exact hw16ProjectiveOneOutlierHomeomorph_denominator i₀ i a b hab (f.symm (e.symm v)) hv.2
  apply ((hw16ProjectiveSpectralRead_smoothOn i₀ i b).comp hg hsource).congr
  intro v hv
  change hw16ProjectiveAffineCoordinate i₀ i (f.symm (e.symm v)) =
    hw16ProjectiveSpectralRead i₀ i b (g v)
  rw [← hF v]
  exact (hw16ProjectiveOneOutlierHomeomorph_read i₀ i a b hab (f.symm (e.symm v)) hv.2).symm

/-- The printed CP^(n-1) diffeomorphism, with the usual affine charts on the
actual scalar quotient and the original Hermitian orbit manifold. -/
def homework16_4_oneOutlier_projectiveDiffeomorph (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    letI := hw16ProjectiveAffineChartedSpace i₀
    letI := hw16OrbitNativeChartedSpace (hw16OneOutlierBase i₀ a b)
    Diffeomorph (𝓘(ℝ,hw16ProjectiveModel i₀))
      (𝓘(ℝ,hw16LiftableOrbitVelocities (hw16OneOutlierBase i₀ a b))) P
      (hw16OneOutlierNativeOrbit i₀ a b) ∞ := by
  letI := hw16ProjectiveAffineChartedSpace i₀
  letI := hw16OrbitNativeChartedSpace (hw16OneOutlierBase i₀ a b)
  exact
    { toEquiv := (homework16_4_oneOutlier_projectiveHomeomorph i₀ a b hab).toEquiv
      contMDiff_toFun := hw16ProjectiveOneOutlierHomeomorph_contMDiff i₀ a b hab
      contMDiff_invFun := hw16ProjectiveOneOutlierHomeomorph_symm_contMDiff i₀ a b hab }

#print axioms hw16ProjectiveOneOutlierHomeomorph_rep
#print axioms hw16ProjectiveOneOutlierHomeomorph_contMDiff
#print axioms hw16ProjectiveOneOutlierHomeomorph_symm_contMDiff
#print axioms homework16_4_oneOutlier_projectiveDiffeomorph
end CannasHarness.Smooth.Ch21HW16

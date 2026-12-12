import CannasHarness.Chapter21ActualHW16SpectralFlagEquivalence

/-! The orthogonal flag space has the conventional topology inherited from its
family of ambient projectors, independently of the fixed-spectrum orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Topology
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

scoped instance hw16OrthogonalSpectralFlagTopology (ls : ι → ℝ) :
    TopologicalSpace (Hw16OrthogonalSpectralFlag ls) :=
  TopologicalSpace.induced Hw16OrthogonalSpectralFlag.projector inferInstance

theorem hw16SpectralFlag_projectors_embedding (ls : ι → ℝ) :
    IsEmbedding (Hw16OrthogonalSpectralFlag.projector (ls:=ls)) :=
  ⟨⟨rfl⟩,fun _ _ h => Hw16OrthogonalSpectralFlag.ext_projector (congrFun h)⟩

/-- The reconstruction is the restriction of a true real continuous linear map
in all ambient projector coordinates. -/
def hw16SpectralFlagAmbientAssembly (ls : ι → ℝ) :
    (Set.range ls → H) →L[ℝ] H :=
  ∑ r : Set.range ls, r.val • ContinuousLinearMap.proj r

theorem hw16SpectralFlagAmbientAssembly_apply (ls : ι → ℝ) (F : Set.range ls → H) :
    hw16SpectralFlagAmbientAssembly ls F = ∑ r : Set.range ls, r.val • F r := by
  simp [hw16SpectralFlagAmbientAssembly]

theorem hw16SpectralFlag_assemble_continuous (ls : ι → ℝ) :
    Continuous (Hw16OrthogonalSpectralFlag.assemble (ls:=ls)) := by
  have he : Hw16OrthogonalSpectralFlag.assemble (ls:=ls) =
      hw16SpectralFlagAmbientAssembly ls ∘ Hw16OrthogonalSpectralFlag.projector := by
    funext Q
    exact (hw16SpectralFlagAmbientAssembly_apply ls Q.projector).symm
  rw [he]
  exact (hw16SpectralFlagAmbientAssembly ls).continuous.comp
    (hw16SpectralFlag_projectors_embedding ls).continuous

theorem hw16SpectralFlag_ofUnitary_continuous (ls : ι → ℝ) :
    Continuous (hw16SpectralFlag_ofUnitary ls) := by
  apply (hw16SpectralFlag_projectors_embedding ls).isInducing.continuous_iff.mpr
  exact continuous_pi fun r => hw16ActualUnitaryOrbitMap_continuous (hw16FlagBlockDiagonal ls r)

theorem hw16SpectralFlag_ofUnitary_surjective (ls : ι → ℝ) :
    Function.Surjective (hw16SpectralFlag_ofUnitary ls) := by
  intro Q
  have hQ : Q.assemble ∈ MulAction.orbit U (hw16RealDiagonal ls) :=
    Eq.mp (congrArg (fun S : Set H => Q.assemble ∈ S)
      (homework16_1_fixedSpectrum_eq_actualUnitaryOrbit ls)) Q.assemble_mem_fixedSpectrum
  obtain ⟨A,ha⟩ := hQ
  exact ⟨A,Hw16OrthogonalSpectralFlag.assemble_injective
    ((hw16SpectralFlag_ofUnitary_assemble ls A).trans ha)⟩

theorem hw16OrthogonalSpectralFlagCompactSpace (ls : ι → ℝ) :
    CompactSpace (Hw16OrthogonalSpectralFlag ls) := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (hw16ActualUnitaryGroup_compact (ι:=ι))
  exact ⟨by
    rw [← Set.range_eq_univ.mpr (hw16SpectralFlag_ofUnitary_surjective ls)]
    exact isCompact_range (hw16SpectralFlag_ofUnitary_continuous ls)⟩

/-- General multiplicities: a homeomorphism from the actual projector flag
space, with independent inherited topology, to the literal fixed-spectrum set. -/
def homework16_4_fixedSpectrum_orthogonalFlagHomeomorph (ls : ι → ℝ) :
    Hw16OrthogonalSpectralFlag ls ≃ₜ hw16HermitianFixedSpectrum ls := by
  letI := hw16OrthogonalSpectralFlagCompactSpace ls
  let e := homework16_4_fixedSpectrum_orthogonalFlagEquiv ls
  have he : Continuous e := (hw16SpectralFlag_assemble_continuous ls).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

def hw16SpectralFlag_nativeOrbitHomeomorph (ls : ι → ℝ) :
    Hw16OrthogonalSpectralFlag ls ≃ₜ MulAction.orbit U (hw16RealDiagonal ls) :=
  (homework16_4_fixedSpectrum_orthogonalFlagHomeomorph ls).trans
    (Homeomorph.setCongr (homework16_1_fixedSpectrum_eq_actualUnitaryOrbit ls))

theorem hw16SpectralFlag_nativeOrbitHomeomorph_coe (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    (hw16SpectralFlag_nativeOrbitHomeomorph ls Q : H) = Q.assemble := rfl

#print axioms hw16SpectralFlag_projectors_embedding
#print axioms hw16SpectralFlag_ofUnitary_surjective
#print axioms hw16OrthogonalSpectralFlagCompactSpace
#print axioms homework16_4_fixedSpectrum_orthogonalFlagHomeomorph
end CannasHarness.Smooth.Ch21HW16

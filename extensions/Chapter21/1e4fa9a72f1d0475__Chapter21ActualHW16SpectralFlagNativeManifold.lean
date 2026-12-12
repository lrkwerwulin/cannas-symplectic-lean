import CannasHarness.Chapter21ActualHW16SpectralFlagTopology
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The general orthogonal-projector flag model, with its actual inherited
topology, has the matching finite-dimensional smooth atlas. The reconstruction
and both coordinate changes are compared to the accepted orbit atlas. -/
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

abbrev hw16SpectralFlagModel (ls : ι → ℝ) :=
  hw16LiftableOrbitVelocities (hw16RealDiagonal ls)

abbrev hw16SpectralFlagOrbit (ls : ι → ℝ) :=
  MulAction.orbit U (hw16RealDiagonal ls)

def hw16SpectralFlagNativeChart (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    OpenPartialHomeomorph (Hw16OrthogonalSpectralFlag ls) (hw16SpectralFlagModel ls) :=
  (hw16SpectralFlag_nativeOrbitHomeomorph ls).transOpenPartialHomeomorph
    (hw16OrbitNativeChart (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q))

@[implicit_reducible]
def hw16SpectralFlagNativeChartedSpace (ls : ι → ℝ) :
    ChartedSpace (hw16SpectralFlagModel ls) (Hw16OrthogonalSpectralFlag ls) where
  atlas := Set.range (hw16SpectralFlagNativeChart ls)
  chartAt := hw16SpectralFlagNativeChart ls
  mem_chart_source := fun Q => hw16OrbitNativeChart_source_self (hw16RealDiagonal ls)
    (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)
  chart_mem_atlas := fun Q => ⟨Q,rfl⟩

theorem hw16SpectralFlagNativeChart_forward (ls : ι → ℝ) (Q W : Hw16OrthogonalSpectralFlag ls) :
    hw16SpectralFlagNativeChart ls Q W =
      hw16OrbitNativeChart (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)
        (hw16SpectralFlag_nativeOrbitHomeomorph ls W) := rfl

theorem hw16SpectralFlagNativeChart_backward (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls)
    (x : hw16SpectralFlagModel ls) :
    (hw16SpectralFlagNativeChart ls Q).symm x =
      (hw16SpectralFlag_nativeOrbitHomeomorph ls).symm
        ((hw16OrbitNativeChart (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).symm x) := rfl

theorem hw16SpectralFlagNativeChart_target (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    (hw16SpectralFlagNativeChart ls Q).target =
      (hw16OrbitNativeChart (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).target := rfl

theorem hw16SpectralFlagNativeChart_source (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    (hw16SpectralFlagNativeChart ls Q).source =
      (hw16SpectralFlag_nativeOrbitHomeomorph ls) ⁻¹'
        (hw16OrbitNativeChart (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).source := rfl

theorem hw16SpectralFlagNativeChart_transition_smooth (ls : ι → ℝ) (Q W : Hw16OrthogonalSpectralFlag ls) :
    ContDiffOn ℝ ∞ ((hw16SpectralFlagNativeChart ls Q).symm.trans (hw16SpectralFlagNativeChart ls W))
      ((hw16SpectralFlagNativeChart ls Q).symm.trans (hw16SpectralFlagNativeChart ls W)).source := by
  let f := hw16SpectralFlag_nativeOrbitHomeomorph ls
  let e := hw16OrbitNativeChart (hw16RealDiagonal ls) (f Q)
  let e' := hw16OrbitNativeChart (hw16RealDiagonal ls) (f W)
  have hS : ((hw16SpectralFlagNativeChart ls Q).symm.trans (hw16SpectralFlagNativeChart ls W)).source =
      (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source]
    ext x
    change x ∈ e.target ∧ f (f.symm (e.symm x)) ∈ e'.source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source
    rw [f.apply_symm_apply]
  rw [hS]
  apply (hw16OrbitNativeTransition_smooth (hw16RealDiagonal ls) (f Q) (f W)).congr
  intro x _
  change e' (f (f.symm (e.symm x))) = e' (e.symm x)
  rw [f.apply_symm_apply]

theorem hw16SpectralFlagNative_isManifold (ls : ι → ℝ) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    IsManifold 𝓘(ℝ,hw16SpectralFlagModel ls) ∞ (Hw16OrthogonalSpectralFlag ls) := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (hw16SpectralFlagNativeChart ls) at he
  change e' ∈ Set.range (hw16SpectralFlagNativeChart ls) at he'
  obtain ⟨Q,rfl⟩ := he
  obtain ⟨W,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using hw16SpectralFlagNativeChart_transition_smooth ls Q W

theorem hw16SpectralFlagNative_extChart (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    extChartAt 𝓘(ℝ,hw16SpectralFlagModel ls) Q = (hw16SpectralFlagNativeChart ls Q).toPartialEquiv := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
  rfl

theorem hw16FlagRealDiagonalOrbit_extChart (ls : ι → ℝ) (y : hw16SpectralFlagOrbit ls) :
    letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
    extChartAt 𝓘(ℝ,hw16SpectralFlagModel ls) y = (hw16OrbitNativeChart (hw16RealDiagonal ls) y).toPartialEquiv := by
  letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
  rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
  rfl

theorem hw16SpectralFlag_nativeOrbitHomeomorph_contMDiff (ls : ι → ℝ) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
    ContMDiff 𝓘(ℝ,hw16SpectralFlagModel ls) 𝓘(ℝ,hw16SpectralFlagModel ls) ∞
      (hw16SpectralFlag_nativeOrbitHomeomorph ls) := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  letI := hw16SpectralFlagNative_isManifold ls
  letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
  letI := homework16_3_actual_orbit_isManifold (hw16RealDiagonal ls)
  let f := hw16SpectralFlag_nativeOrbitHomeomorph ls
  apply contMDiff_iff.mpr
  refine ⟨f.continuous,?_⟩
  intro Q y
  rw [hw16SpectralFlagNative_extChart,hw16FlagRealDiagonalOrbit_extChart]
  let e := hw16OrbitNativeChart (hw16RealDiagonal ls) (f Q)
  let e' := hw16OrbitNativeChart (hw16RealDiagonal ls) y
  have hS : (hw16SpectralFlagNativeChart ls Q).target ∩
      (hw16SpectralFlagNativeChart ls Q).symm ⁻¹' (f ⁻¹' e'.source) = (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    ext x
    change x ∈ e.target ∧ f (f.symm (e.symm x)) ∈ e'.source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source
    rw [f.apply_symm_apply]
  change ContDiffOn ℝ ∞ (fun x => e' (f (f.symm (e.symm x))))
    ((hw16SpectralFlagNativeChart ls Q).target ∩
      (hw16SpectralFlagNativeChart ls Q).symm ⁻¹' (f ⁻¹' e'.source))
  rw [hS]
  exact (hw16OrbitNativeTransition_smooth (hw16RealDiagonal ls) (f Q) y).congr
    (fun x _ => congrArg e' (f.apply_symm_apply (e.symm x)))

theorem hw16SpectralFlag_nativeOrbitHomeomorph_symm_contMDiff (ls : ι → ℝ) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
    ContMDiff 𝓘(ℝ,hw16SpectralFlagModel ls) 𝓘(ℝ,hw16SpectralFlagModel ls) ∞
      (hw16SpectralFlag_nativeOrbitHomeomorph ls).symm := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  letI := hw16SpectralFlagNative_isManifold ls
  letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
  letI := homework16_3_actual_orbit_isManifold (hw16RealDiagonal ls)
  let f := hw16SpectralFlag_nativeOrbitHomeomorph ls
  apply contMDiff_iff.mpr
  refine ⟨f.symm.continuous,?_⟩
  intro y Q
  rw [hw16SpectralFlagNative_extChart,hw16FlagRealDiagonalOrbit_extChart]
  let e := hw16OrbitNativeChart (hw16RealDiagonal ls) y
  let e' := hw16OrbitNativeChart (hw16RealDiagonal ls) (f Q)
  have hS : e.target ∩ e.symm ⁻¹' (f.symm ⁻¹' (hw16SpectralFlagNativeChart ls Q).source) =
      (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    ext x
    change x ∈ e.target ∧ f (f.symm (e.symm x)) ∈ e'.source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source
    rw [f.apply_symm_apply]
  change ContDiffOn ℝ ∞ (fun x => e' (f (f.symm (e.symm x))))
    (e.target ∩ e.symm ⁻¹' (f.symm ⁻¹' (hw16SpectralFlagNativeChart ls Q).source))
  rw [hS]
  exact (hw16OrbitNativeTransition_smooth (hw16RealDiagonal ls) y (f Q)).congr
    (fun x _ => congrArg e' (f.apply_symm_apply (e.symm x)))

/-- Actual general flagged projection orbit, with the native smooth atlas on
the literal projector data and the comparison given by weighted reconstruction. -/
def homework16_4_orthogonalFlag_nativeDiffeomorph (ls : ι → ℝ) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
    Diffeomorph 𝓘(ℝ,hw16SpectralFlagModel ls) 𝓘(ℝ,hw16SpectralFlagModel ls)
      (Hw16OrthogonalSpectralFlag ls) (hw16SpectralFlagOrbit ls) ∞ := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal ls)
  exact
    { toEquiv := (hw16SpectralFlag_nativeOrbitHomeomorph ls).toEquiv
      contMDiff_toFun := hw16SpectralFlag_nativeOrbitHomeomorph_contMDiff ls
      contMDiff_invFun := hw16SpectralFlag_nativeOrbitHomeomorph_symm_contMDiff ls }

#print axioms hw16SpectralFlagNative_isManifold
#print axioms hw16SpectralFlag_nativeOrbitHomeomorph_contMDiff
#print axioms hw16SpectralFlag_nativeOrbitHomeomorph_symm_contMDiff
#print axioms homework16_4_orthogonalFlag_nativeDiffeomorph
end CannasHarness.Smooth.Ch21HW16

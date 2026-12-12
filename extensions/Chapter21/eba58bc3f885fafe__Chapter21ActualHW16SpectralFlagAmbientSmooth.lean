import CannasHarness.Chapter21ActualHW16SpectralFlagNativeManifold
import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeGluing

/-! Both sides of every flag chart are smooth in the conventional ambient
projector realization. The inverse uses actual smooth unitary lifts; the chart
map extends by the literal weighted sum followed by an ambient orbit chart. -/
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

private theorem hw16SpectralFlagNativeProjector_fromLift (ls : ι → ℝ)
    (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) (x : hw16SpectralFlagModel ls)
    (hx : x ∈ (hw16SpectralFlagNativeChart ls Q).target) :
    ((hw16SpectralFlagNativeChart ls Q).symm x).projector r =
      let y := hw16SpectralFlag_nativeOrbitHomeomorph ls Q
      let C := hw16OrbitSelectedPatch (hw16RealDiagonal ls) y
      let L := hw16OrbitNativeModelTransport (hw16RealDiagonal ls) y
      C.coordinateLift (L x) • hw16FlagBlockDiagonal ls r := by
  let ξ := hw16RealDiagonal ls
  let f := hw16SpectralFlag_nativeOrbitHomeomorph ls
  let y := f Q
  let C := hw16OrbitSelectedPatch ξ y
  let L := hw16OrbitNativeModelTransport ξ y
  let Y := (hw16OrbitNativeChart ξ y).symm x
  let A := C.coordinateLift (L x)
  have hy : (Y:H) = C.coordinateMap (L x) :=
    hw16OrbitNativeChart_symm_ambient ξ y x hx
  have hC : L x ∈ C.coordinateDomain :=
    (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  have ha : A • ξ = (Y:H) := by
    change C.lift (C.coordinateMap (L x)) • ξ = (Y:H)
    rw [← hy]
    exact C.lift_represents _ (by rw [hy]; exact C.coordinateMap_mem_target _ hC) Y.property
  have hQ : f.symm Y = hw16SpectralFlag_ofUnitary ls A := by
    apply Hw16OrthogonalSpectralFlag.assemble_injective
    calc
      (f.symm Y).assemble = (f (f.symm Y):H) :=
        (hw16SpectralFlag_nativeOrbitHomeomorph_coe ls (f.symm Y)).symm
      _ = (Y:H) := congrArg Subtype.val (f.apply_symm_apply Y)
      _ = (hw16SpectralFlag_ofUnitary ls A).assemble :=
        ((hw16SpectralFlag_ofUnitary_assemble ls A).trans ha).symm
  exact congrArg (fun W : Hw16OrthogonalSpectralFlag ls => W.projector r) hQ

/-- The actual inverse chart in the ambient product of Hermitian matrices is
smooth, not merely a topological inverse. -/
theorem hw16SpectralFlag_nativeProjectorChart_smooth (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    ContDiffOn ℝ ∞ (fun x => ((hw16SpectralFlagNativeChart ls Q).symm x).projector)
      (hw16SpectralFlagNativeChart ls Q).target := by
  apply contDiffOn_pi.mpr
  intro r
  let ξ := hw16RealDiagonal ls
  let f := hw16SpectralFlag_nativeOrbitHomeomorph ls
  let y := f Q
  let C := hw16OrbitSelectedPatch ξ y
  let L := (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap
  let A : hw16SpectralFlagModel ls → U := fun x => C.coordinateLift (L x)
  have ha : ContDiffOn ℝ ∞ (fun x => (A x:M)) (hw16SpectralFlagNativeChart ls Q).target :=
    C.coordinateLift_smooth.comp L.contDiff.contDiffOn
      (fun x hx => (hw16OrbitNativeChart_target_iff ξ y x).mp hx)
  have hstar : ContDiffOn ℝ ∞ (fun x => ((A x:M)ᴴ)) (hw16SpectralFlagNativeChart ls Q).target :=
    (starL' ℝ : M ≃L[ℝ] M).contDiff.comp_contDiffOn ha
  let g : hw16SpectralFlagModel ls → M :=
    fun x => (A x:M) * (hw16FlagBlockDiagonal ls r : M) * (A x:M)ᴴ
  have hg : ContDiffOn ℝ ∞ g (hw16SpectralFlagNativeChart ls Q).target :=
    (ha.mul contDiffOn_const).mul hstar
  let T : M →L[ℝ] H := selfAdjointPartL ℝ M
  apply (T.contDiff.comp_contDiffOn hg).congr
  intro x hx
  have h := hw16SpectralFlagNativeProjector_fromLift ls Q r x hx
  rw [h]
  apply Subtype.ext
  change (g x) = ((T (g x)):M)
  exact (show IsSelfAdjoint (g x) from
    selfAdjoint.mem_iff.mp ((A x) • hw16FlagBlockDiagonal ls r).property).coe_selfAdjointPart_apply ℝ |>.symm

/-- The orbit chart admits its explicit smooth extension to the ambient
projector coordinates, by taking the actual weighted reconstruction first. -/
def hw16SpectralFlagNativeAmbientRead (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls)
    (F : Set.range ls → H) : hw16SpectralFlagModel ls :=
  let y := hw16SpectralFlag_nativeOrbitHomeomorph ls Q
  let C := hw16OrbitSelectedPatch (hw16RealDiagonal ls) y
  (hw16OrbitNativeModelTransport (hw16RealDiagonal ls) y).symm
    (C.coordinateInverse (hw16SpectralFlagAmbientAssembly ls F))

theorem hw16SpectralFlagNativeAmbientRead_smooth (ls : ι → ℝ) (Q : Hw16OrthogonalSpectralFlag ls) :
    ContDiffOn ℝ ∞ (hw16SpectralFlagNativeAmbientRead ls Q)
      ((hw16SpectralFlagAmbientAssembly ls) ⁻¹'
        (hw16OrbitSelectedPatch (hw16RealDiagonal ls) (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).slice.chart.target) := by
  let y := hw16SpectralFlag_nativeOrbitHomeomorph ls Q
  let C := hw16OrbitSelectedPatch (hw16RealDiagonal ls) y
  let L := (hw16OrbitNativeModelTransport (hw16RealDiagonal ls) y).symm.toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn (C.coordinateInverse_smooth.comp
    (hw16SpectralFlagAmbientAssembly ls).contDiff.contDiffOn (fun _ hx => hx))

theorem hw16SpectralFlagNativeChart_byAmbientRead (ls : ι → ℝ) (Q W : Hw16OrthogonalSpectralFlag ls) :
    hw16SpectralFlagNativeChart ls Q W = hw16SpectralFlagNativeAmbientRead ls Q W.projector := by
  rw [hw16SpectralFlagNativeChart_forward,hw16OrbitNativeChart_apply]
  change _ = (hw16OrbitNativeModelTransport (hw16RealDiagonal ls)
    (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).symm
      ((hw16OrbitSelectedPatch (hw16RealDiagonal ls)
        (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).coordinateInverse
          (hw16SpectralFlagAmbientAssembly ls W.projector))
  have h : (hw16SpectralFlag_nativeOrbitHomeomorph ls W : H) =
      hw16SpectralFlagAmbientAssembly ls W.projector :=
    (hw16SpectralFlag_nativeOrbitHomeomorph_coe ls W).trans
      (hw16SpectralFlagAmbientAssembly_apply ls W.projector).symm
  exact congrArg (fun z : H => (hw16OrbitNativeModelTransport (hw16RealDiagonal ls)
    (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).symm
      ((hw16OrbitSelectedPatch (hw16RealDiagonal ls)
        (hw16SpectralFlag_nativeOrbitHomeomorph ls Q)).coordinateInverse z)) h

theorem hw16SpectralFlag_nativeProjectors_contMDiff (ls : ι → ℝ) :
    letI := hw16SpectralFlagNativeChartedSpace ls
    ContMDiff 𝓘(ℝ,hw16SpectralFlagModel ls) 𝓘(ℝ,Set.range ls → H) ∞
      (Hw16OrthogonalSpectralFlag.projector (ls:=ls)) := by
  letI := hw16SpectralFlagNativeChartedSpace ls
  letI := hw16SpectralFlagNative_isManifold ls
  apply contMDiff_iff.mpr
  refine ⟨(hw16SpectralFlag_projectors_embedding ls).continuous,?_⟩
  intro Q F
  rw [hw16SpectralFlagNative_extChart,extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_source,PartialEquiv.refl_coe,Function.comp_def,
    id_eq,Set.preimage_univ,Set.inter_univ]
  exact hw16SpectralFlag_nativeProjectorChart_smooth ls Q

#print axioms hw16SpectralFlag_nativeProjectorChart_smooth
#print axioms hw16SpectralFlagNativeAmbientRead_smooth
#print axioms hw16SpectralFlagNativeChart_byAmbientRead
#print axioms hw16SpectralFlag_nativeProjectors_contMDiff
end CannasHarness.Smooth.Ch21HW16

import CannasHarness.Chapter22ActualHW17CoadjointStabilizerLieGroup
import CannasHarness.Chapter22ActualHW17KksNativeOrbitTangent

/-! The literal radical in original Homework 17 (3) is the exact image
of the Lie algebra of the constructed embedded stabilizer under its
actual native inclusion differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Set Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "JD" => 𝓘(ℝ,D)
local notation "J" => 𝓘(ℝ,E)
local notation "St[" η "]" => (actualCoadjointStabilizer (G := G) I η : Type _)
local notation "K[" η "]" => stabilizerHorzKernelAtOne (G := G) I η
local notation "JSt[" η "]" => 𝓘(ℝ,K[η])
local notation "𝔤" => GroupLieAlgebra I G

def actualNativeStabilizerLieAlgebraInclusion (ξ : D) :
    GroupLieAlgebra JSt[ξ] St[ξ] →L[ℝ] 𝔤 :=
  mfderiv JSt[ξ] I (actualNativeStabilizerInclusion (G := G) I ξ) (1 : St[ξ])

omit [FiniteDimensional ℝ E] in
theorem stabilizerHorzKernelAtOne_eq_actual_derivative_kernel (ξ : D) :
    K[ξ] = LinearMap.ker (actualCoadjointOrbitDerivative (G := G) I ξ).toLinearMap := by
  let χ := extChartAt I (1 : G)
  let u := χ (1 : G)
  let C : G → D := fun g => actualCoadjoint I g ξ
  have hS : MDifferentiableAt J I χ.symm u :=
    (actualGroupChartSymm_smoothAtBase (G := G) I).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I JD C (1 : G) :=
    (actualCoadjointOrbit_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hd : fderiv ℝ (coadjointOrbitInChart I ξ (1 : G)) u =
      actualCoadjointOrbitDerivative (G := G) I ξ := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv J JD (C ∘ χ.symm) u = _
    have h1 : χ.symm u = (1 : G) := actualGroupChartBase (G := G) I
    rw [mfderiv_comp_of_eq hC hS h1,h1]
    let A : E →L[ℝ] D := mfderiv I JD C (1 : G)
    let B : E →L[ℝ] E := mfderiv J I χ.symm u
    change A.comp B = _
    have hB : B = ContinuousLinearMap.id ℝ E := actualGroupChartSymm_derivativeAtBase (G := G) I
    rw [hB,ContinuousLinearMap.comp_id]
    rfl
  change LinearMap.ker (fderiv ℝ (coadjointOrbitInChart I ξ (1 : G)) u).toLinearMap = _
  rw [hd]

theorem actualNativeStabilizerLieAlgebraInclusion_injective (ξ : D) :
    Injective (actualNativeStabilizerLieAlgebraInclusion (G := G) I ξ) :=
  actualNativeStabilizerInclusion_derivative_injective I ξ (1 : St[ξ])

theorem actualNativeStabilizerLieAlgebra_range_eq_orbit_kernel (ξ : D) :
    LinearMap.range (actualNativeStabilizerLieAlgebraInclusion (G := G) I ξ).toLinearMap =
      LinearMap.ker (actualCoadjointOrbitDerivative (G := G) I ξ).toLinearMap := by
  let i := actualNativeStabilizerInclusion (G := G) I ξ
  let C : G → D := fun g => actualCoadjoint I g ξ
  let d : K[ξ] →L[ℝ] E := actualNativeStabilizerLieAlgebraInclusion (G := G) I ξ
  let A : E →L[ℝ] D := actualCoadjointOrbitDerivative (G := G) I ξ
  have hci : C ∘ i = fun _ : St[ξ] => ξ := by
    funext a
    exact (actualCoadjointStabilizer_mem I ξ a.val).mp a.property
  have hi : MDifferentiableAt JSt[ξ] I i (1 : St[ξ]) :=
    (actualNativeStabilizerInclusion_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I JD C (i (1 : St[ξ])) :=
    (actualCoadjointOrbit_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp (1 : St[ξ]) hC hi
  rw [hci,mfderiv_const] at h
  have hzero : A.comp d = 0 := h.symm
  have hle : LinearMap.range d.toLinearMap ≤ LinearMap.ker A.toLinearMap := by
    rintro _ ⟨k,rfl⟩
    exact congrArg (fun T : K[ξ] →L[ℝ] D => T k) hzero
  change LinearMap.range d.toLinearMap = LinearMap.ker A.toLinearMap
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hfin := LinearMap.finrank_range_of_inj
    (show Injective d.toLinearMap from actualNativeStabilizerLieAlgebraInclusion_injective I ξ)
  rw [hfin]
  exact congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S)
    (stabilizerHorzKernelAtOne_eq_actual_derivative_kernel I ξ)

local instance hw17StabilizerE_complete : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance hw17StabilizerParentLieThree : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)

/-- Original (3): the radical of ξ([X,Y]) is the Lie algebra of the
actual coadjoint stabilizer, as a literal embedded subspace of 𝔤. -/
theorem homework17_3_actual_orbit_radical_eq_stabilizer_lie_algebra (ξ : D) :
    LinearMap.ker (Kks.signedPairing 𝔤 (nativeCovectorDrop (G := G) I ξ)) =
      LinearMap.range (actualNativeStabilizerLieAlgebraInclusion (G := G) I ξ).toLinearMap := by
  rw [actualNativeStabilizerLieAlgebra_range_eq_orbit_kernel,
    Kks.signedPairing_kernel_eq_velocity_kernel]
  ext X
  simp only [LinearMap.mem_ker]
  rw [← nativeOrbitDerivative_drop I]
  constructor
  · intro h
    apply nativeCovectorDrop_injective (G := G) I
    rw [map_zero]
    exact h
  · intro h
    change nativeOrbitDerivative (G := G) I ξ X = 0 at h
    rw [h,map_zero]

#print axioms stabilizerHorzKernelAtOne_eq_actual_derivative_kernel
#print axioms actualNativeStabilizerLieAlgebraInclusion_injective
#print axioms actualNativeStabilizerLieAlgebra_range_eq_orbit_kernel
#print axioms homework17_3_actual_orbit_radical_eq_stabilizer_lie_algebra
end CannasHarness.Smooth.Ch22HW17.NativeGroup

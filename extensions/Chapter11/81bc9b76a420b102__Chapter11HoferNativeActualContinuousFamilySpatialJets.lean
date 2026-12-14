import CannasHarness.Chapter11HoferNativeActualTransverseIntersectionOrientation
import CannasHarness.Chapter11HoferNativeBubbleFirstJets

/-! Actual finite-space derivative columns varying along the
original real time and original source point. The contact target
column is continuous in the real tangent bundle; no continuous
global manifold coordinate trivialization is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

omit [IsManifold IE ∞ M] in
theorem native_hofer_actual_time_slice_spatial_lift_column_eq_joint_vertical_column
    {W : Set (ℝ×P)} (hW : IsOpen W) (a : ℝ×P→ℝ) (u : ℝ×P→M)
    (ha : ContDiffOn ℝ ∞ a W) (hu : ContMDiffOn ITP IE ∞ u W)
    (z : ℝ×P) (hz : z∈W) (e : P) :
    nativeHoferActualLiftedDiskDifferential (E:=E) (fun x=>a (z.1,x)) (fun x=>u (z.1,x)) z.2 e=
      (fderiv ℝ a z (0,e),mfderiv ITP IE u z (0,e)) := by
  let j : P→ℝ×P := fun x=>(z.1,x)
  let L := ContinuousLinearMap.inr ℝ ℝ P
  have hJ : HasFDerivAt j L z.2 := (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hJM : MDifferentiableAt IP ITP j z.2 := hJ.differentiableAt.mdifferentiableAt
  have hDm : mfderiv IP ITP j z.2=L := mfderiv_eq_fderiv.trans hJ.fderiv
  have haD : DifferentiableAt ℝ a (j z.2) := (ha.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have huD : MDifferentiableAt ITP IE u (j z.2) :=
    (hu.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  have hU := huD.comp z.2 hJM
  have hA := haD.comp z.2 hJ.differentiableAt
  have hsp := native_symplectization_product_actual_derivative (u∘j) (a∘j) z.2 e hU hA
  change nativeHoferActualLiftedDiskDifferential (E:=E) (a∘j) (u∘j) z.2 e=_
  rw [show nativeHoferActualLiftedDiskDifferential (E:=E) (a∘j) (u∘j) z.2 e=
    (fderiv ℝ (a∘j) z.2 e,mfderiv IP IE (u∘j) z.2 e) from hsp,
    (haD.hasFDerivAt.comp z.2 hJ).fderiv,mfderiv_comp z.2 huD hJM,hDm]
  rfl

theorem native_hofer_actual_joint_vertical_tangent_column_continuousOn
    {W : Set (ℝ×P)} (hW : IsOpen W) (u : ℝ×P→M)
    (hu : ContMDiffOn ITP IE ∞ u W) (e : P) :
    ContinuousOn (fun z : ℝ×P=>(⟨u z,mfderiv ITP IE u z (0,e)⟩ : TB)) W := by
  let j : (ℝ×P)→TangentBundle ITP (ℝ×P) := fun z=>⟨z,(0,e)⟩
  have hj : Continuous j :=
    (tangentBundleModelSpaceHomeomorph ITP).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hT := hu.continuousOn_tangentMapWithin (by simp) hW.uniqueMDiffOn
  exact (hT.comp hj.continuousOn (fun _ hz=>hz)).congr (fun z hz=>by
    change (⟨u z,mfderiv ITP IE u z (0,e)⟩ : TB)=⟨u z,mfderivWithin ITP IE u W z (0,e)⟩
    rw [mfderivWithin_of_isOpen hW hz])

theorem native_hofer_actual_moving_path_spatial_lift_column_continuousOn
    {N : Set ℝ} {W : Set (ℝ×P)} (hW : IsOpen W) (a : ℝ×P→ℝ) (u : ℝ×P→M)
    (ha : ContDiffOn ℝ ∞ a W) (hu : ContMDiffOn ITP IE ∞ u W)
    (γ : ℝ→ℝ×P) (hγ : ContinuousOn γ N) (hM : MapsTo γ N W) (e : P) :
    let d := fun t=>nativeHoferActualLiftedDiskDifferential (E:=E) (fun x=>a ((γ t).1,x))
      (fun x=>u ((γ t).1,x)) (γ t).2 e
    ContinuousOn (fun t=>(d t).1) N ∧ ContinuousOn (fun t=>(⟨u (γ t),(d t).2⟩ : TB)) N := by
  have hH : ContinuousOn (fun z : ℝ×P=>fderiv ℝ a z (0,e)) W :=
    (ha.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have hT := native_hofer_actual_joint_vertical_tangent_column_continuousOn hW u hu e
  refine ⟨(hH.comp hγ hM).congr ?_,(hT.comp hγ hM).congr ?_⟩
  · intro t ht
    exact congrArg Prod.fst
      (native_hofer_actual_time_slice_spatial_lift_column_eq_joint_vertical_column hW a u ha hu (γ t) (hM ht) e)
  · intro t ht
    exact congrArg (fun z : ℝ×E=>(⟨u (γ t),z.2⟩ : TB))
      (native_hofer_actual_time_slice_spatial_lift_column_eq_joint_vertical_column hW a u ha hu (γ t) (hM ht) e)

#print axioms native_hofer_actual_time_slice_spatial_lift_column_eq_joint_vertical_column
#print axioms native_hofer_actual_joint_vertical_tangent_column_continuousOn
#print axioms native_hofer_actual_moving_path_spatial_lift_column_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeIntersection

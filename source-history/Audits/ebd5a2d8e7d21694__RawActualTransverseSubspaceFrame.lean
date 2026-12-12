import CannasHarness.Chapter28ActualMarkedDiskFromSubspaceFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.RawActualTransverseSubspaceFrame
open CannasHarness.Chapter28ActualTransverseSubspaceFrame

abbrev RawE := ℝ × ℂ
def rawPassive : Submodule ℝ RawE := (ContinuousLinearMap.snd ℝ ℝ ℂ).toLinearMap.ker
def rawActive : Submodule ℝ RawE := (ContinuousLinearMap.fst ℝ ℝ ℂ).toLinearMap.ker

private theorem rawPassive_disjoint_active : Disjoint rawPassive rawActive := by
  apply Submodule.disjoint_def.mpr
  intro z hz hw
  exact Prod.ext hw hz

private theorem rawPassive_sup_active : rawPassive⊔rawActive=(⊤:Submodule ℝ RawE) := by
  apply eq_top_iff.mpr
  intro z _
  exact Submodule.mem_sup.mpr ⟨(z.1,0),rfl,(0,z.2),rfl,by simp⟩

/-- A literal real-passive/complex-active decomposition, with no
supplied total ambient map, tested using the actual product
subspaces and the exact continuous linear assembly. -/
theorem raw_real_complex_frame_uses_actual_subspace_axes :
    let L := actualTransverseSubspaceFrame rawPassive rawActive
      (ContinuousLinearEquiv.refl ℝ rawActive)
    Injective L ∧ L.toLinearMap.range=⊤ ∧
      ∀ (x:rawPassive)(z:rawActive),L (x,z)=(x.val.1,z.val.2) := by
  let e := ContinuousLinearEquiv.refl ℝ rawActive
  refine ⟨actualTransverseSubspaceFrame_injective rawPassive rawActive e rawPassive_disjoint_active,
    (actualTransverseSubspaceFrame_range rawPassive rawActive e).trans rawPassive_sup_active,?_⟩
  intro x z
  change x.val+z.val=(x.val.1,z.val.2)
  have hx : x.val.2=0 := x.property
  have hz : z.val.1=0 := z.property
  exact Prod.ext (by change x.val.1+z.val.1=x.val.1;rw [hz,add_zero])
    (by change x.val.2+z.val.2=z.val.2;rw [hx,zero_add])

#print axioms raw_real_complex_frame_uses_actual_subspace_axes
end CannasHarness.RawActualTransverseSubspaceFrame

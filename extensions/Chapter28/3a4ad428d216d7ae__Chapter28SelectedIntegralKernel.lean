import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi

/-! Literal integral coefficient map for unchanged selected normals.
Its actual kernel is saturated and its actual quotient is torsion-free.
Neither integral surjectivity nor connected torus kernel is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Module
namespace CannasHarness.Chapter28SelectedIntegralKernel
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

def actualSelectedIntegralNormalMap : (s→ℤ)→ₗ[ℤ]Gamma where
  toFun z := ∑i,z i•normal i.val
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' k a := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

/-- Same original D-vectors and actual integer coefficients, not an
abstract isomorphic lattice with a different normal realization. -/
theorem actualSelectedIntegralNormalMap_ambient_value (z : s→ℤ) :
    (actualSelectedIntegralNormalMap Gamma normal s z).val=
      ∑i,(z i : ℝ)•(normal i.val).val := by
  change Gamma.subtype (∑i,z i•normal i.val)=_
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,Int.cast_smul_eq_zsmul ℝ]

/-- Saturation is proved in the actual coefficient lattice. It holds
for signed nonzero integer factors, not only positive natural factors. -/
theorem actual_selected_integral_kernel_saturated (k : ℤ) (hk : k≠0) (z : s→ℤ)
    (hz : k•z∈(actualSelectedIntegralNormalMap Gamma normal s).ker) :
    z∈(actualSelectedIntegralNormalMap Gamma normal s).ker := by
  let f := actualSelectedIntegralNormalMap Gamma normal s
  change f (k•z)=0 at hz
  rw [map_smul] at hz
  have hD := congrArg (fun v : Gamma ↦ v.val) hz
  change k•(f z).val=(0 : D) at hD
  rw [← Int.cast_smul_eq_zsmul ℝ] at hD
  have hkR : (k : ℝ)≠0 := by exact_mod_cast hk
  have hzero : (f z).val=0 := (smul_eq_zero.mp hD).resolve_left hkR
  change f z=0
  exact Subtype.ext hzero

/-- The native module quotient by this actual kernel is torsion-free.
This says nothing yet about the integral cokernel of the normal map. -/
theorem actual_selected_integral_kernel_quotient_torsion_free
    (q : (s→ℤ) ⧸ (actualSelectedIntegralNormalMap Gamma normal s).ker)
    (k : ℤ) (hk : k≠0) (h : k•q=0) : q=0 := by
  let f := actualSelectedIntegralNormalMap Gamma normal s
  let e := f.quotKerEquivRange
  have he := congrArg e h
  simp only [map_smul,map_zero] at he
  have hD := congrArg (fun y : f.range ↦ y.val.val) he
  change k•(e q).val.val=(0 : D) at hD
  rw [← Int.cast_smul_eq_zsmul ℝ] at hD
  have hkR : (k : ℝ)≠0 := by exact_mod_cast hk
  have hzero : (e q).val.val=0 := (smul_eq_zero.mp hD).resolve_left hkR
  apply e.injective
  simpa only [map_zero] using (Subtype.ext (Subtype.ext hzero) : e q=0)

end CannasHarness.Chapter28SelectedIntegralKernel

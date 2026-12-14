import CannasHarness.Chapter24ActualFirstOrbitProjectionSmooth

/-! Literal fixed-first-factor sections of the original saturated
product. The unit choice is the previous actual unit representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitFixedProductSection
open Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow Ch24ActualOrbitPatchCoordinates

variable {C H V : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace H] [ChartedSpace C H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (B : Opens V)

def nativeOrbitFixedFactor (g : H) (v : B) : nativeSaturatedProductDomain (H := H) B :=
  ⟨(g,v.val),mem_univ _,v.property⟩

omit [NormedSpace ℝ V] in
theorem native_orbitFixedFactor_unit [One H] (v : B) :
    nativeOrbitFixedFactor B (1 : H) v = nativeOrbitUnit B v := rfl

omit [NormedSpace ℝ V] in
theorem native_orbitFixedFactor_restore (z : nativeSaturatedProductDomain (H := H) B) :
    nativeOrbitFixedFactor B z.val.1 ⟨z.val.2,z.property.2⟩ = z :=
  Subtype.ext (Prod.ext rfl rfl)

local instance : ChartedSpace (C × V) (H × V) := nativeActionSliceProductCharts C H V
local notation "T" => nativeSaturatedProductDomain (H := H) B
local notation "IC" => 𝓘(ℝ,C)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,C × V)

theorem native_orbitFixedFactor_smooth (g : H) :
    ContMDiff IV IP ∞ (nativeOrbitFixedFactor B g) := by
  apply (ContMDiff.subtypeVal_comp_iff T (nativeOrbitFixedFactor B g)).mp
  let f : B → H × V := fun v ↦ (g,v.val)
  change ContMDiff IV IP ∞ f
  have hconst : ContMDiff IV IC ∞ (fun _ : B ↦ g) := contMDiff_const
  have hval : ContMDiff IV IV ∞ (Subtype.val : B → V) := contMDiff_subtype_val
  have hprod : ContMDiff IV (ModelWithCorners.prod IC IV) ∞ f := hconst.prodMk hval
  let P (I : ModelWithCorners ℝ (C × V) (C × V)) : Prop := ContMDiff IV I ∞ f
  have h := congrArg P (modelWithCornersSelf_prod (𝕜 := ℝ) (E := C) (F := V))
  exact (show P IP from Eq.mp h.symm (show P (ModelWithCorners.prod IC IV) from hprod))

#print axioms native_orbitFixedFactor_unit
#print axioms native_orbitFixedFactor_restore
#print axioms native_orbitFixedFactor_smooth
end CannasHarness.Smooth.Ch24ActualOrbitFixedProductSection


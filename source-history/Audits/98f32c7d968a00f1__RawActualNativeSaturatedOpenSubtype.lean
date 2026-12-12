import CannasHarness.Chapter28ActualNativeSaturatedOpenSubtype

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.RawActualNativeSaturatedOpenSubtype
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedOpenSubtype

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "O" => (Ioo (0:ℝ) 1)
local notation "μ" => (fun x:ℝ↦x+2)
local notation "ν" => (@id ℝ)

def literalShiftPartial : PartialDiffeomorph IR IR ℝ ℝ ∞ where
  toPartialEquiv := {
    toFun := μ
    invFun := fun y↦y-2
    source := μ ⁻¹' O
    target := ν ⁻¹' O
    map_source' := fun _ hp↦hp
    map_target' := by
      intro y hy
      change y-2+2∈O
      rwa [sub_add_cancel]
    left_inv' := fun _ _↦add_sub_cancel_right _ _
    right_inv' := fun _ _↦sub_add_cancel _ _ }
  open_source := isOpen_Ioo.preimage (continuous_id.add continuous_const)
  open_target := isOpen_Ioo.preimage continuous_id
  contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

/-- Literal translation on two different native open carriers, with
actual inverse and no supplied subtype maps or atlas. -/
theorem literalShiftMomentWindows :
    let U : Opens ℝ := ⟨μ ⁻¹' O,isOpen_Ioo.preimage (continuous_id.add continuous_const)⟩
    let V : Opens ℝ := ⟨ν ⁻¹' O,isOpen_Ioo.preimage continuous_id⟩
    ∃e:Diffeomorph IR IR U V ∞,
      (∀x:U,(e x:ℝ)=(x:ℝ)+2) ∧
      (∀y:V,(e.symm y:ℝ)=(y:ℝ)-2) ∧
      Form.pullback (E:=ℝ) (F:=ℝ) (fun x:U↦(e x:ℝ)) (0:Form ℝ ℝ 2)=
        Form.pullback (E:=ℝ) (F:=ℝ) (Subtype.val:U→ℝ) (0:Form ℝ ℝ 2) := by
  have hΩ (p:ℝ) (_:p∈literalShiftPartial.source) :
      Form.pullback (E:=ℝ) (F:=ℝ) (literalShiftPartial:ℝ→ℝ) (0:Form ℝ ℝ 2) p=0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  obtain ⟨e,hF,hB,_,hC⟩ := exists_actualNativeSaturatedSubtypes μ ν
    (continuous_id.add continuous_const) continuous_id O isOpen_Ioo literalShiftPartial rfl rfl
    (0:Form ℝ ℝ 2) (0:Form ℝ ℝ 2) (fun _ _↦rfl) hΩ
  exact ⟨e,hF,hB,hC⟩

#print axioms literalShiftMomentWindows
end CannasHarness.RawActualNativeSaturatedOpenSubtype

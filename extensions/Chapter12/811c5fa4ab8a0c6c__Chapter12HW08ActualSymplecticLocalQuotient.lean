import CannasHarness.Chapter12HW08ActualSymplecticSquareRoot
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual continuous section of the original inverse-pullback orbit
map. Given the fixed B and a nearby C, invert the genuine B-flat and
take the actual small B-self-adjoint operator square root. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Function Topology Module
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def actualSymplecticFlat (B : ActualSymplecticForms E) : E ≃L[ℝ] SympDual E := by
  let L : SympDual E ≃ₗ[ℝ] Module.Dual ℝ E :=
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] SympDual E).symm
  have hDim : finrank ℝ E = finrank ℝ (SympDual E) :=
    (L.finrank_eq.trans Subspace.dual_finrank_eq).symm
  have hInj : Function.Injective B.1.toLinearMap := B.2.2
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).1 hInj
  exact (LinearEquiv.ofBijective B.1.toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv

theorem actual_symplectic_flat_applies_literal (B : ActualSymplecticForms E) (x y : E) :
    actualSymplecticFlat B x y=B.1 x y := rfl

def actualSymplecticRelativeOperator (B C : ActualSymplecticForms E) : SympEnd E :=
  (actualSymplecticFlat B).symm.toContinuousLinearMap.comp C.1

theorem actual_symplectic_relative_pairing (B C : ActualSymplecticForms E) (x y : E) :
    B.1 (actualSymplecticRelativeOperator B C x) y=C.1 x y := by
  rw [← actual_symplectic_flat_applies_literal B]
  change actualSymplecticFlat B ((actualSymplecticFlat B).symm (C.1 x)) y = C.1 x y
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem actual_symplectic_relative_pairing_right (B C : ActualSymplecticForms E) (x y : E) :
    B.1 x (actualSymplecticRelativeOperator B C y)=C.1 x y := by
  rw [actual_symplectic_form_skew B x,actual_symplectic_relative_pairing B C y x]
  exact (actual_symplectic_form_skew C x y).symm

def actualSymplecticRelativeCorrection (B C : ActualSymplecticForms E) :
    actualSymplecticSelfAdjoint B.1 :=
  ⟨actualSymplecticRelativeOperator B C-1,by
    intro x y
    change B.1 (actualSymplecticRelativeOperator B C x-x) y =
      B.1 x (actualSymplecticRelativeOperator B C y-y)
    rw [map_sub,sub_apply,map_sub,actual_symplectic_relative_pairing B C x y,
      actual_symplectic_relative_pairing_right B C x y]⟩

theorem actual_symplectic_relative_correction_center (B : ActualSymplecticForms E) :
    actualSymplecticRelativeCorrection B B=0 := by
  have he : actualSymplecticRelativeOperator B B=1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply B.2.2
    exact ContinuousLinearMap.ext (fun y => actual_symplectic_relative_pairing B B x y)
  apply Subtype.ext
  change actualSymplecticRelativeOperator B B-1=0
  rw [he,sub_self]

theorem actual_symplectic_relative_correction_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticRelativeCorrection B) := by
  have h : Continuous (fun C : ActualSymplecticForms E => actualSymplecticRelativeOperator B C-1) :=
    (continuous_const.clm_comp actual_symplectic_form_coe_continuous).sub continuous_const
  exact h.subtype_mk (fun C => (actualSymplecticRelativeCorrection B C).2)

def actualSymplecticOrbitWindow (B : ActualSymplecticForms E) : Set (ActualSymplecticForms E) :=
  (actualSymplecticRelativeCorrection B) ⁻¹' (actualSymplecticSquareOpenPartial B.1).target

theorem actual_symplectic_orbit_window_is_open (B : ActualSymplecticForms E) :
    IsOpen (actualSymplecticOrbitWindow B) :=
  (actualSymplecticSquareOpenPartial B.1).open_target.preimage
    (actual_symplectic_relative_correction_continuous B)

theorem actual_symplectic_orbit_window_contains_base (B : ActualSymplecticForms E) :
    B∈actualSymplecticOrbitWindow B := by
  change actualSymplecticRelativeCorrection B B∈(actualSymplecticSquareOpenPartial B.1).target
  rw [actual_symplectic_relative_correction_center]
  exact actual_symplectic_square_open_partial_zero B.1

def actualSymplecticRootOffset (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) : actualSymplecticSelfAdjoint B.1 :=
  (actualSymplecticSquareOpenPartial B.1).symm (actualSymplecticRelativeCorrection B C.1)

theorem actual_symplectic_root_offset_norm (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) :
    ‖(actualSymplecticRootOffset B C).1‖<1/4 :=
  (actual_symplectic_square_root_exact B.1 (actualSymplecticRelativeCorrection B C.1) C.2).1

theorem actual_symplectic_root_offset_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticRootOffset B) := by
  let e := actualSymplecticSquareOpenPartial B.1
  let g : actualSymplecticOrbitWindow B → actualSymplecticSelfAdjoint B.1 :=
    fun C => actualSymplecticRelativeCorrection B C.1
  have hg : Continuous g := (actual_symplectic_relative_correction_continuous B).comp continuous_subtype_val
  exact e.continuousOn_symm.comp_continuous hg (fun C => C.2)

def actualSymplecticForwardRootUnit (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) : SympGL E :=
  Units.oneSub (-(actualSymplecticRootOffset B C).1) (by
    rw [norm_neg]
    exact (actual_symplectic_root_offset_norm B C).trans (by norm_num))

theorem actual_symplectic_forward_root_value (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) :
    (actualSymplecticForwardRootUnit B C : SympEnd E) = 1+(actualSymplecticRootOffset B C).1 := by
  rw [actualSymplecticForwardRootUnit,Units.val_oneSub,sub_neg_eq_add]

theorem actual_symplectic_forward_root_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticForwardRootUnit B) := by
  apply (Units.isOpenEmbedding_val (R:=SympEnd E)).isInducing.continuous_iff.2
  have hf : (Units.val : SympGL E → SympEnd E) ∘ actualSymplecticForwardRootUnit B =
      (fun C => (1:SympEnd E)+(actualSymplecticRootOffset B C).1) :=
    funext (actual_symplectic_forward_root_value B)
  rw [hf]
  exact continuous_const.add (continuous_subtype_val.comp (actual_symplectic_root_offset_continuous B))

def actualSymplecticOrbitLocalSection (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) : SympGL E := (actualSymplecticForwardRootUnit B C)⁻¹

theorem actual_symplectic_orbit_local_section_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticOrbitLocalSection B) :=
  continuous_inv.comp (actual_symplectic_forward_root_continuous B)

theorem actual_symplectic_orbit_local_section_exact (B : ActualSymplecticForms E)
    (C : actualSymplecticOrbitWindow B) : actualSymplecticOrbitLocalSection B C • B=C.1 := by
  let T := actualSymplecticRootOffset B C
  let R : SympEnd E := 1+T.1
  have hSquare : R*R=actualSymplecticRelativeOperator B C.1 := by
    have h := (actual_symplectic_square_root_exact
      B.1 (actualSymplecticRelativeCorrection B C.1) C.2).2
    change R*R=1+(actualSymplecticRelativeOperator B C.1-1) at h
    rwa [show (1:SympEnd E)+(actualSymplecticRelativeOperator B C.1-1) =
      actualSymplecticRelativeOperator B C.1 by abel_nf] at h
  have hR (x y : E) : B.1 (R x) y=B.1 x (R y) := by
    change B.1 (x+T.1 x) y=B.1 x (y+T.1 y)
    rw [map_add,add_apply,map_add,T.2 x y]
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  change (actualSymplecticOrbitLocalSection B C • B).1 x y=C.1.1 x y
  rw [actual_symplectic_action_literal,actualSymplecticOrbitLocalSection,inv_inv,
    actual_symplectic_forward_root_value B C]
  calc
    _ = B.1 ((R*R) x) y := (hR (R x) y).symm
    _ = _ := by rw [hSquare,actual_symplectic_relative_pairing]

#print axioms actual_symplectic_flat_applies_literal
#print axioms actual_symplectic_relative_pairing
#print axioms actual_symplectic_orbit_window_is_open
#print axioms actual_symplectic_orbit_window_contains_base
#print axioms actual_symplectic_root_offset_continuous
#print axioms actual_symplectic_orbit_local_section_continuous
#print axioms actual_symplectic_orbit_local_section_exact
end CannasHarness.Smooth.Ch12HW08SymplecticTopology

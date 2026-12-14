import CannasHarness.Chapter21ActualUnitarySpecialSlice

/-!
Compatibility of two genuine native determinant-zero slice charts,
on the overlap of their literal special-unitary patches. The models
are the original determinant kernels at the two possibly different
centers; the chosen diagonal indices may differ as well. The change
of coordinates is literally the first component of the original
native U(n) determinant chart after the first slice inclusion.
No global SU(n) atlas is installed or compared to an older atlas.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace CannasHarness.Chapter21ActualUnitarySpecialSliceOverlap

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- An overlap point is a genuine first slice coordinate whose
literal representative belongs to the second actual ambient chart. -/
def specialSliceOverlap (j k : n) (g h : UG) (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    Set (NativeDetKernel g) :=
  specialSliceTarget j g hg ∩ (specialSliceParam j g hg) ⁻¹' (nativeDetOpenChart k h hh).source

theorem specialSliceOverlap_open (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    IsOpen (specialSliceOverlap j k g h hg hh) :=
  (specialSliceParam_contMDiffOn j g hg).continuousOn.isOpen_inter_preimage
    (specialSliceTarget_open j g hg) (nativeDetOpenChart k h hh).open_source

/-- The actual coordinate change uses the first component of the
second native ambient determinant chart, without lifting a new phase. -/
def specialSliceTransition (j k : n) (g h : UG) (hg : unitaryDet g = 1) (hh : unitaryDet h = 1)
    (w : NativeDetKernel g) : NativeDetKernel h :=
  (nativeDetOpenChart k h hh (specialSliceParam j g hg w)).1

/-- The native overlap really is the pullback of the second original
open SU patch along the inverse of the first original slice chart. -/
theorem specialSliceOverlap_iff_literal (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) (w : ↥(specialSliceTarget j g hg)) :
    w.val ∈ specialSliceOverlap j k g h hg hh ↔
      ((specialSliceHomeomorph j g hg).symm w).val ∈ specialSliceSource k h hh := by
  change (w.val ∈ specialSliceTarget j g hg ∧
    specialSliceParam j g hg w.val ∈ (nativeDetOpenChart k h hh).source) ↔
      specialToUnitary ((specialSliceHomeomorph j g hg).symm w).val ∈
        (nativeDetOpenChart k h hh).source
  rw [specialSliceHomeomorph_inverse_inclusion]
  exact ⟨And.right, fun hw => ⟨w.prop, hw⟩⟩

theorem specialSliceTransition_full_readout (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    nativeDetOpenChart k h hh (specialSliceParam j g hg w) =
      (specialSliceTransition j k g h hg hh w, 0) := by
  apply Prod.ext
  · rfl
  · exact (nativeDetOpenChart_snd_zero_iff_special k h hh hw.2).mpr
      (specialSliceParam_mem_special j g hg hw.1)

/-- At valid overlapping points the old stock group homeomorphisms
agree with the literal first-component coordinate change. -/
theorem specialSliceTransition_literal (j k : n) (g h : UG) (hg : unitaryDet g = 1)
    (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    ((specialSliceHomeomorph k h hh)
      ⟨((specialSliceHomeomorph j g hg).symm ⟨w, hw.1⟩).val,
        (specialSliceOverlap_iff_literal j k g h hg hh ⟨w, hw.1⟩).mp hw⟩).val =
      specialSliceTransition j k g h hg hh w := by
  change (nativeDetOpenChart k h hh
    (specialToUnitary ((specialSliceHomeomorph j g hg).symm ⟨w, hw.1⟩).val)).1 = _
  exact congrArg (fun q : UG => (nativeDetOpenChart k h hh q).1)
    (specialSliceHomeomorph_inverse_inclusion j g hg ⟨w,hw.1⟩)

theorem specialSliceTransition_representative (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    specialSliceParam k h hh (specialSliceTransition j k g h hg hh w) =
      specialSliceParam j g hg w := by
  change (nativeDetOpenChart k h hh).symm (specialSliceTransition j k g h hg hh w, 0) = _
  rw [← specialSliceTransition_full_readout j k g h hg hh hw,
    (nativeDetOpenChart k h hh).left_inv hw.2]

theorem specialSliceTransition_maps (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    MapsTo (specialSliceTransition j k g h hg hh)
      (specialSliceOverlap j k g h hg hh) (specialSliceOverlap k j h g hh hg) := by
  intro w hw
  constructor
  · change (specialSliceTransition j k g h hg hh w, (0 : ℝ)) ∈
      (nativeDetOpenChart k h hh).target
    rw [← specialSliceTransition_full_readout j k g h hg hh hw]
    exact (nativeDetOpenChart k h hh).map_source hw.2
  · change specialSliceParam k h hh (specialSliceTransition j k g h hg hh w) ∈
      (nativeDetOpenChart j g hg).source
    rw [specialSliceTransition_representative j k g h hg hh hw]
    exact specialSliceParam_mem_source j g hg hw.1

theorem specialSliceTransition_leftInv (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    LeftInvOn (specialSliceTransition k j h g hh hg) (specialSliceTransition j k g h hg hh)
      (specialSliceOverlap j k g h hg hh) := by
  intro w hw
  change (nativeDetOpenChart j g hg
    (specialSliceParam k h hh (specialSliceTransition j k g h hg hh w))).1 = w
  rw [specialSliceTransition_representative j k g h hg hh hw,
    specialSliceParam_full_readout j g hg hw.1]

/-- Smoothness on the entire actual overlap uses the original native
chart inverse into U(n), then the other actual native chart and
the continuous-linear first projection. -/
theorem specialSliceTransition_contDiffOn (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    ContDiffOn ℝ ∞ (specialSliceTransition j k g h hg hh) (specialSliceOverlap j k g h hg hh) := by
  let F := NativeDetKernel g
  let E := NativeDetKernel h
  let r : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  have hr : ContDiff ℝ ∞ (r : E × ℝ → E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E × ℝ) (F := E) r
  have h₁ : ContMDiffOn 𝓘(ℝ,F) IK ∞ (specialSliceParam j g hg)
      (specialSliceOverlap j k g h hg hh) :=
    (specialSliceParam_contMDiffOn j g hg).mono inter_subset_left
  have h₂ : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E × ℝ) ∞
      (nativeDetOpenChart k h hh ∘ specialSliceParam j g hg)
      (specialSliceOverlap j k g h hg hh) :=
    (nativeDetOpenChart_forward_smoothOn k h hh).comp h₁ (fun _ hw => hw.2)
  exact (hr.contMDiff.comp_contMDiffOn h₂).contDiffOn

/-- The two valid literal zero-slice charts change coordinates by
a genuine open partial homeomorphism, with the other direction as
literal inverse. It is smooth both ways on the exact open sets. -/
def specialSliceTransitionHomeomorph (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    OpenPartialHomeomorph (NativeDetKernel g) (NativeDetKernel h) where
  toPartialEquiv := {
    toFun := specialSliceTransition j k g h hg hh
    invFun := specialSliceTransition k j h g hh hg
    source := specialSliceOverlap j k g h hg hh
    target := specialSliceOverlap k j h g hh hg
    map_source' := specialSliceTransition_maps j k g h hg hh
    map_target' := specialSliceTransition_maps k j h g hh hg
    left_inv' := specialSliceTransition_leftInv j k g h hg hh
    right_inv' := specialSliceTransition_leftInv k j h g hh hg }
  open_source := specialSliceOverlap_open j k g h hg hh
  open_target := specialSliceOverlap_open k j h g hh hg
  continuousOn_toFun := (specialSliceTransition_contDiffOn j k g h hg hh).continuousOn
  continuousOn_invFun := (specialSliceTransition_contDiffOn k j h g hh hg).continuousOn

theorem specialSliceTransitionHomeomorph_smooth (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    ContDiffOn ℝ ∞ (specialSliceTransitionHomeomorph j k g h hg hh)
      (specialSliceTransitionHomeomorph j k g h hg hh).source ∧
    ContDiffOn ℝ ∞ (specialSliceTransitionHomeomorph j k g h hg hh).symm
      (specialSliceTransitionHomeomorph j k g h hg hh).target :=
  ⟨specialSliceTransition_contDiffOn j k g h hg hh, specialSliceTransition_contDiffOn k j h g hh hg⟩

#print axioms specialSliceOverlap_open
#print axioms specialSliceOverlap_iff_literal
#print axioms specialSliceTransition_literal
#print axioms specialSliceTransition_representative
#print axioms specialSliceTransitionHomeomorph
#print axioms specialSliceTransitionHomeomorph_smooth
end CannasHarness.Chapter21ActualUnitarySpecialSliceOverlap

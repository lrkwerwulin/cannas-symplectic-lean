import CannasHarness.Chapter21ActualUnitaryDeterminantOpenChart

/-!
A local slice on the original, literal special-unitary subgroup with its
unchanged subtype topology. Its coordinates arise by taking the zero
scalar row of the already verified native U(n) determinant chart.
The inclusion parametrization is native smooth into that same U(n)
manifold. No smooth structure is declared on the whole of SU(n).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitarySpecialSlice

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantCoordinates
  Chapter21ActualUnitaryDeterminantOpenChart

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "SG" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- The unchanged matrix inclusion on the literal stock SU carrier. -/
def specialToUnitary (s : SG) : UG :=
  ⟨s.val, Matrix.specialUnitaryGroup_le_unitaryGroup s.prop⟩

theorem continuous_specialToUnitary :
    Continuous (specialToUnitary : SG → UG) :=
  (continuous_subtype_val : Continuous (fun s : SG => s.val)).subtype_mk _

/-- The actual source is open in the stock special-unitary subgroup's
original topology; it is not a replacement carrier for the ambient U. -/
def specialSliceSource (j : n) (g : UG) (hg : unitaryDet g = 1) : Set SG :=
  specialToUnitary ⁻¹' (nativeDetOpenChart j g hg).source

theorem specialSliceSource_open (j : n) (g : UG) (hg : unitaryDet g = 1) :
    IsOpen (specialSliceSource j g hg) :=
  (nativeDetOpenChart j g hg).open_source.preimage continuous_specialToUnitary

/-- The literal zero row inside the ambient chart target, expressed as
an open subset of the original determinant-kernel model. -/
def specialSliceTarget (j : n) (g : UG) (hg : unitaryDet g = 1) : Set (NativeDetKernel g) :=
  (fun w => (w, (0 : ℝ))) ⁻¹' (nativeDetOpenChart j g hg).target

theorem specialSliceTarget_open (j : n) (g : UG) (hg : unitaryDet g = 1) :
    IsOpen (specialSliceTarget j g hg) :=
  (nativeDetOpenChart j g hg).open_target.preimage
    ((ContinuousLinearMap.inl ℝ (NativeDetKernel g) ℝ).continuous)

/-- The genuine center of the chart, regarded in the original subgroup. -/
def specialSliceCenter (g : UG) (hg : unitaryDet g = 1) : SG :=
  ⟨g.val, (unitaryDet_eq_one_iff_special g).mp hg⟩

theorem specialSliceCenter_mem (j : n) (g : UG) (hg : unitaryDet g = 1) :
    specialSliceCenter g hg ∈ specialSliceSource j g hg := by
  change g ∈ (nativeDetOpenChart j g hg).source
  exact nativeDetOpenChart_center j g hg

/-- The original native ambient chart inverse restricted to its zero
scalar row, with its literal values in the unchanged U(n). -/
def specialSliceParam (j : n) (g : UG) (hg : unitaryDet g = 1)
    (w : NativeDetKernel g) : UG :=
  (nativeDetOpenChart j g hg).symm (w, 0)

theorem specialSliceParam_mem_source (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    specialSliceParam j g hg w ∈ (nativeDetOpenChart j g hg).source :=
  (nativeDetOpenChart j g hg).map_target hw

theorem specialSliceParam_mem_special (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    (specialSliceParam j g hg w).val ∈ Matrix.specialUnitaryGroup n ℂ := by
  apply (nativeDetOpenChart_snd_zero_iff_special j g hg
    (specialSliceParam_mem_source j g hg hw)).mp
  rw [specialSliceParam, (nativeDetOpenChart j g hg).right_inv hw]

/-- The actual full chart at points of the subgroup has its literal
second coordinate zero. In particular its first coordinate belongs
to the exact open slice target without choosing a rectangle. -/
theorem specialSliceReadout_mem_target (j : n) (g : UG) (hg : unitaryDet g = 1)
    {s : SG} (hs : s ∈ specialSliceSource j g hg) :
    (nativeDetOpenChart j g hg (specialToUnitary s)).1 ∈ specialSliceTarget j g hg := by
  let q := specialToUnitary s
  have hq : q ∈ (nativeDetOpenChart j g hg).source := hs
  have hz := (nativeDetOpenChart_snd_zero_iff_special j g hg hq).mpr s.prop
  change ((nativeDetOpenChart j g hg q).1, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target
  rw [← hz, Prod.eta]
  exact (nativeDetOpenChart j g hg).map_source hq

/-- On the actual open patch this uses the forward native determinant
chart, and its exact existing inverse on the zero row. -/
def specialSliceHomeomorph (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ↥(specialSliceSource j g hg) ≃ₜ ↥(specialSliceTarget j g hg) where
  toFun s :=
    ⟨(nativeDetOpenChart j g hg (specialToUnitary s.val)).1,
      specialSliceReadout_mem_target j g hg s.prop⟩
  invFun w :=
    ⟨⟨(specialSliceParam j g hg w.val).val, specialSliceParam_mem_special j g hg w.prop⟩,
      specialSliceParam_mem_source j g hg w.prop⟩
  left_inv s := by
    let q := specialToUnitary s.val
    have hq : q ∈ (nativeDetOpenChart j g hg).source := s.prop
    have hz := (nativeDetOpenChart_snd_zero_iff_special j g hg hq).mpr s.val.prop
    apply Subtype.ext
    apply Subtype.ext
    change (specialSliceParam j g hg (nativeDetOpenChart j g hg q).1).val = q.val
    rw [specialSliceParam, ← hz, Prod.eta, (nativeDetOpenChart j g hg).left_inv hq]
  right_inv w := by
    apply Subtype.ext
    change (nativeDetOpenChart j g hg (specialSliceParam j g hg w.val)).1 = w.val
    rw [specialSliceParam, (nativeDetOpenChart j g hg).right_inv w.prop]
  continuous_toFun := by
    have hu : Continuous (fun s : ↥(specialSliceSource j g hg) =>
        specialToUnitary s.val) := continuous_specialToUnitary.comp continuous_subtype_val
    have hφ := (nativeDetOpenChart j g hg).continuousOn.comp_continuous hu
      (fun s : ↥(specialSliceSource j g hg) => s.prop)
    exact (continuous_fst.comp hφ).subtype_mk _
  continuous_invFun := by
    have hi : Continuous (fun w : ↥(specialSliceTarget j g hg) => (w.val, (0 : ℝ))) :=
      ((ContinuousLinearMap.inl ℝ (NativeDetKernel g) ℝ).continuous).comp continuous_subtype_val
    have hφ := (nativeDetOpenChart j g hg).continuousOn_symm.comp_continuous hi
      (fun w : ↥(specialSliceTarget j g hg) => w.prop)
    have hv := (continuous_subtype_val : Continuous (fun q : UG => q.val)).comp hφ
    have hs : Continuous (fun w : ↥(specialSliceTarget j g hg) =>
        (⟨(specialSliceParam j g hg w.val).val,
          specialSliceParam_mem_special j g hg w.prop⟩ : SG)) :=
      hv.subtype_mk (fun w => specialSliceParam_mem_special j g hg w.prop)
    exact hs.subtype_mk (fun w => specialSliceParam_mem_source j g hg w.prop)

theorem specialSliceParam_center (j : n) (g : UG) (hg : unitaryDet g = 1) :
    specialSliceParam j g hg (nativeDetOpenChart j g hg g).1 = g := by
  have hq := nativeDetOpenChart_center j g hg
  have hz := (nativeDetOpenChart_snd_zero_iff_special j g hg hq).mpr
    ((unitaryDet_eq_one_iff_special g).mp hg)
  rw [specialSliceParam, ← hz, Prod.eta, (nativeDetOpenChart j g hg).left_inv hq]

theorem specialSliceParam_full_readout (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    nativeDetOpenChart j g hg (specialSliceParam j g hg w) = (w, 0) :=
  (nativeDetOpenChart j g hg).right_inv hw

/-- The inverse slice homeomorphism is exactly the ambient parameter
map after composition with the literal inclusion, not merely an
existential chart on the same topological type. -/
theorem specialSliceHomeomorph_inverse_inclusion (j : n) (g : UG) (hg : unitaryDet g = 1)
    (w : ↥(specialSliceTarget j g hg)) :
    specialToUnitary ((specialSliceHomeomorph j g hg).symm w).val =
      specialSliceParam j g hg w.val :=
  rfl

theorem specialSliceParam_contMDiffOn (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContMDiffOn 𝓘(ℝ,NativeDetKernel g) IK ∞ (specialSliceParam j g hg)
      (specialSliceTarget j g hg) := by
  let T := NativeDetKernel g
  let i : T →L[ℝ] (T × ℝ) := ContinuousLinearMap.inl ℝ T ℝ
  have hi : ContDiff ℝ ∞ (i : T → T × ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := T) (F := T × ℝ) i
  exact (nativeDetOpenChart_inverse_smoothOn j g hg).comp hi.contMDiff.contMDiffOn
    (fun _ hw => hw)

#print axioms specialSliceSource_open
#print axioms specialSliceTarget_open
#print axioms specialSliceCenter_mem
#print axioms specialSliceParam_mem_special
#print axioms specialSliceHomeomorph
#print axioms specialSliceHomeomorph_inverse_inclusion
#print axioms specialSliceParam_center
#print axioms specialSliceParam_full_readout
#print axioms specialSliceParam_contMDiffOn
end CannasHarness.Chapter21ActualUnitarySpecialSlice

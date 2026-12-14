import CannasHarness.Chapter21ActualUnitarySpecialSliceTangent

/-!
The genuine native determinant differential and the true ambient
complex matrix determinant differential are compared on the original
unitary carrier, with its unchanged native Gram atlas. The one-by-one
entry differential is injective by the real radial retraction in the
already verified unit-phase atlas. For the original determinant-zero
slice this proves that its actual ambient matrix derivative annihilates
the actual matrix determinant differential. We do not compare atlases
or rebuild a global special-unitary geometry.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientDeterminant

open Smooth.Ch26FullUnitary Smooth.Ch26SpecialUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantCoordinates
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceTangent
open Chapter29LiteralBookCylinderSphere (BookUnitPhase bookPhase_norm)
open Chapter29LiteralBookSphereNativePhase
open Chapter29LiteralBookAuthorLevelPhaseRatio (bookUnitize bookUnitizeValue bookUnitizeValue_of_ne)
open Chapter29LiteralBookAuthorLevelNativePhaseParameters (bookNativeUnitize_contMDiffAt)

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)

attribute [local instance] unitaryOneNativeChartedSpace unitaryOne_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IR ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

/-- The identical scalar entry of the actual singleton unitary matrix. -/
def nativeUnitaryOneEntry (z : U1) : ℂ := entry z.val

open scoped Matrix.Norms.Elementwise in
theorem nativeUnitaryOneEntry_smooth : ContMDiff IR IC ∞ nativeUnitaryOneEntry := by
  let S := Chapter21ActualUnitaryOneCircle.Mat
  let L : S →L[ℝ] ℂ := actualAmbientEntry.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContMDiff 𝓘(ℝ,S) IC ∞ L := L.contDiff.contMDiff
  exact hL.comp unitaryOneIncl_contMDiff

private theorem nativeUnitaryOneEntry_norm (z : U1) : ‖nativeUnitaryOneEntry z‖ = 1 :=
  bookPhase_norm (actualUnitaryOneCircle z)

private theorem nativeUnitaryOneEntry_ne_zero (z : U1) : nativeUnitaryOneEntry z ≠ 0 :=
  norm_ne_zero_iff.mp ((nativeUnitaryOneEntry_norm z).trans_ne one_ne_zero)

/-- Native left retraction: take the actual unit complex phase of a
nonzero scalar and read it back into the original singleton matrix. -/
def nativeUnitaryOneRetract : ℂ → U1 :=
  actualUnitaryOneCircle.symm ∘ bookUnitize

private theorem nativeUnitaryOneRetract_leftInv :
    nativeUnitaryOneRetract ∘ nativeUnitaryOneEntry = id := by
  funext z
  have he : bookUnitize (nativeUnitaryOneEntry z) = actualUnitaryOneCircle z := by
    apply Subtype.ext
    change bookUnitizeValue (nativeUnitaryOneEntry z) = nativeUnitaryOneEntry z
    rw [bookUnitizeValue_of_ne (nativeUnitaryOneEntry_ne_zero z), nativeUnitaryOneEntry_norm,
      Complex.ofReal_one, div_one]
  change actualUnitaryOneCircle.symm (bookUnitize (nativeUnitaryOneEntry z)) = z
  rw [he, actualUnitaryOneCircle.symm_apply_apply]

theorem nativeUnitaryOneEntry_tangent_leftInv (z : U1) :
    (mfderiv IC IR nativeUnitaryOneRetract (nativeUnitaryOneEntry z)).comp
      (mfderiv IR IC nativeUnitaryOneEntry z) = ContinuousLinearMap.id ℝ ℝ := by
  have hR : MDifferentiableAt IC IR nativeUnitaryOneRetract (nativeUnitaryOneEntry z) := by
    have hs : ContMDiffAt IC IR ∞ nativeUnitaryOneRetract (nativeUnitaryOneEntry z) :=
      unitaryOneCircle_inverse_contMDiff.contMDiffAt.comp
        (nativeUnitaryOneEntry z)
        (bookNativeUnitize_contMDiffAt (nativeUnitaryOneEntry z) (nativeUnitaryOneEntry_ne_zero z))
    exact hs.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt IR IC nativeUnitaryOneEntry z :=
    nativeUnitaryOneEntry_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h₀ := mfderiv_comp z hR hE
  have h₁ : mfderiv IR IR (nativeUnitaryOneRetract ∘ nativeUnitaryOneEntry) z =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [nativeUnitaryOneRetract_leftInv, mfderiv_id]
    rfl
  exact h₀.symm.trans h₁

theorem nativeUnitaryOneEntry_tangent_injective (z : U1) :
    Function.Injective (mfderiv IR IC nativeUnitaryOneEntry z) := by
  intro a b h
  have h₀ := nativeUnitaryOneEntry_tangent_leftInv z
  have ha := DFunLike.congr_fun h₀ a
  have hb := DFunLike.congr_fun h₀ b
  change mfderiv IC IR nativeUnitaryOneRetract (nativeUnitaryOneEntry z)
    (mfderiv IR IC nativeUnitaryOneEntry z a) = a at ha
  change mfderiv IC IR nativeUnitaryOneRetract (nativeUnitaryOneEntry z)
    (mfderiv IR IC nativeUnitaryOneEntry z b) = b at hb
  rw [h] at ha
  exact ha.symm.trans hb

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "M" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold

/-- Use the actual matrix readout as a native ambient tangent map. -/
def nativeUnitaryMatrixTangent (q : UG) : K →L[ℝ] M :=
  mfderiv IK IM (fun z : UG => z.val) q

theorem nativeUnitaryDet_tangent_ambient (q : UG) :
    (mfderiv IR IC nativeUnitaryOneEntry (unitaryDet q)).comp (nativeDetDeriv q) =
      (fderiv ℝ (Matrix.det : M → ℂ) q.val).comp (nativeUnitaryMatrixTangent q) := by
  have hE : MDifferentiableAt IR IC nativeUnitaryOneEntry (unitaryDet q) :=
    nativeUnitaryOneEntry_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hD : MDifferentiableAt IK IR (unitaryDet : UG → U1) q :=
    unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hM : MDifferentiableAt IK IM (fun z : UG => z.val) q :=
    actualU_matrix_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IM IC (Matrix.det : M → ℂ) q.val :=
    (actualComplexDet_contDiff_real.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hfactor : nativeUnitaryOneEntry ∘ (unitaryDet : UG → U1) =
      (Matrix.det : M → ℂ) ∘ (fun z : UG => z.val) :=
    funext unitaryDet_entry
  have h₁ := mfderiv_comp q hE hD
  have h₂ := mfderiv_comp q hd hM
  rw [mfderiv_eq_fderiv] at h₂
  have h₀ := mfderiv_congr (I := IK) (I' := IC) (x := q) hfactor
  exact h₁.symm.trans (h₀.trans h₂)

/-- The genuine native determinant-kernel condition is precisely
the literal zero real derivative of the ambient matrix determinant
along the same true native matrix velocity. -/
theorem nativeUnitaryDet_tangent_kernel_iff (q : UG) (v : K) :
    nativeDetDeriv q v = 0 ↔
      fderiv ℝ (Matrix.det : M → ℂ) q.val (nativeUnitaryMatrixTangent q v) = 0 := by
  have h := DFunLike.congr_fun (nativeUnitaryDet_tangent_ambient q) v
  change mfderiv IR IC nativeUnitaryOneEntry (unitaryDet q) (nativeDetDeriv q v) =
    fderiv ℝ (Matrix.det : M → ℂ) q.val (nativeUnitaryMatrixTangent q v) at h
  constructor
  · intro h₀
    rw [h₀, map_zero] at h
    exact h.symm
  · intro h₀
    apply nativeUnitaryOneEntry_tangent_injective (unitaryDet q)
    rw [h, h₀, map_zero]

theorem specialSliceMatrix_tangent (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    fderiv ℝ (fun a => (specialSliceParam j g hg a).val) w =
      (nativeUnitaryMatrixTangent (specialSliceParam j g hg w)).comp
        (specialSliceTangent j g hg w) := by
  let F := NativeDetKernel g
  have hp : MDifferentiableAt 𝓘(ℝ,F) IK (specialSliceParam j g hg) w :=
    ((specialSliceParam_contMDiffOn j g hg).contMDiffAt
      ((specialSliceTarget_open j g hg).mem_nhds hw)).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt IK IM (fun z : UG => z.val) (specialSliceParam j g hg w) :=
    actualU_matrix_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp w hv hp
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- At every point of the genuine local slice, its actual ambient
matrix coordinate derivative satisfies the literal determinant equation. -/
theorem specialSliceMatrix_tangent_det_zero (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) (v : NativeDetKernel g) :
    fderiv ℝ (Matrix.det : M → ℂ) (specialSliceParam j g hg w).val
      (fderiv ℝ (fun a => (specialSliceParam j g hg a).val) w v) = 0 := by
  have hv : specialSliceTangent j g hg w v ∈ (specialSliceTangent j g hg w).range := ⟨v,rfl⟩
  rw [(specialSliceTangent_exact j g hg hw).2] at hv
  rw [specialSliceMatrix_tangent j g hg hw]
  exact (nativeUnitaryDet_tangent_kernel_iff (specialSliceParam j g hg w)
    (specialSliceTangent j g hg w v)).mp hv

#print axioms nativeUnitaryOneEntry_tangent_leftInv
#print axioms nativeUnitaryOneEntry_tangent_injective
#print axioms nativeUnitaryDet_tangent_ambient
#print axioms nativeUnitaryDet_tangent_kernel_iff
#print axioms specialSliceMatrix_tangent
#print axioms specialSliceMatrix_tangent_det_zero
end CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientDeterminant

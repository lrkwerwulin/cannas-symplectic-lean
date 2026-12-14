import CannasHarness.Chapter21ActualUnitaryOneNativeCircle
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Cannas §21.2 p136 b003: the actual complex singleton unitary matrix
group is a smooth Lie group in the proven cut atlas. Matrix multiplication
and inverse are checked by the literal ambient maps and the embedded
smooth-corestriction theorem; the same entry identification carries them
to complex multiplication and conjugation on the existing round circle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexConjugate
namespace CannasHarness.Chapter21ActualUnitaryOneLieGroup
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter29LiteralBookCylinderSphere (BookUnitPhase bookPhase_norm)
open CannasHarness.Chapter29LiteralBookSphereNativePhase
  (bookNativeUnitPhaseChartedSpace bookNativeUnitPhase_isManifold bookNativeUnitPhase_val_contMDiff)

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "IPP" => ModelWithCorners.prod IP IP
local instance : ChartedSpace Mat Mat := chartedSpaceSelf Mat
attribute [local instance] unitaryOneNativeChartedSpace unitaryOne_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem unitaryOneEntry_contMDiff : ContMDiff IP IC ∞ (fun A : U1 => entry A.val) :=
  bookNativeUnitPhase_val_contMDiff.comp unitaryOneCircle_contMDiff

theorem unitaryOneEntry_inverse (A : U1) :
    entry (A⁻¹).val = conj (entry A.val) :=
  entry_star A.val

private theorem matrixOf_contMDiff : ContMDiff IC IM ∞ matrixOf := by
  exact actualAmbientEntry.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff

theorem unitaryOne_mul_contMDiff :
    ContMDiff IPP IP ∞ (fun q : U1 × U1 => q.1 * q.2) := by
  let c := fun q : U1 × U1 => entry q.1.val * entry q.2.val
  have h₁ : ContMDiff IPP IC ∞ (fun q : U1 × U1 => entry q.1.val) :=
    unitaryOneEntry_contMDiff.comp contMDiff_fst
  have h₂ : ContMDiff IPP IC ∞ (fun q : U1 × U1 => entry q.2.val) :=
    unitaryOneEntry_contMDiff.comp contMDiff_snd
  have hc : ContMDiff IPP IC ∞ c :=
    (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) from
        contDiff_fst.mul contDiff_snd).contMDiff.comp (h₁.prodMk_space h₂)
  have hm : ContMDiff IPP IM ∞ (matrixOf ∘ c) := matrixOf_contMDiff.comp hc
  have he : (matrixOf ∘ c) = fun q : U1 × U1 => (q.1 * q.2).val := by
    funext q
    change matrixOf (entry q.1.val * entry q.2.val) = q.1.val * q.2.val
    rw [← entry_mul, matrixOf_entry]
  intro q
  exact unitaryOne_contMDiffAt_iff_ambient.mpr ((he ▸ hm).contMDiffAt)

theorem unitaryOne_inv_contMDiff :
    ContMDiff IP IP ∞ (fun A : U1 => A⁻¹) := by
  let c := fun A : U1 => conj (entry A.val)
  have hc : ContMDiff IP IC ∞ c :=
    (show ContDiff ℝ ∞ (fun z : ℂ => conj z) from
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff).contMDiff.comp unitaryOneEntry_contMDiff
  have hm : ContMDiff IP IM ∞ (matrixOf ∘ c) := matrixOf_contMDiff.comp hc
  have he : (matrixOf ∘ c) = fun A : U1 => (A⁻¹).val := by
    funext A
    change matrixOf (conj (entry A.val)) = (A⁻¹).val
    rw [← unitaryOneEntry_inverse, matrixOf_entry]
  intro A
  exact unitaryOne_contMDiffAt_iff_ambient.mpr ((he ▸ hm).contMDiffAt)

/-- Actual group structure from the stock unitary matrices, not a new group
transported through the entry map. -/
theorem actualUnitaryOneLieGroup : LieGroup IP ∞ U1 where
  contMDiff_mul := unitaryOne_mul_contMDiff
  contMDiff_inv := unitaryOne_inv_contMDiff

/-- The same original circle point with complex multiplication, with no
choice of angle. -/
def roundCircleMul (u v : BookUnitPhase) : BookUnitPhase :=
  ⟨u.val * v.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, bookPhase_norm u, bookPhase_norm v, one_mul])⟩

def roundCircleInv (u : BookUnitPhase) : BookUnitPhase :=
  ⟨conj u.val, mem_sphere_zero_iff_norm.mpr ((Complex.norm_conj u.val).trans (bookPhase_norm u))⟩

theorem unitaryOneCircleDiffeomorph_mul (A B : U1) :
    unitaryOneCircleDiffeomorph (A * B) =
      roundCircleMul (unitaryOneCircleDiffeomorph A) (unitaryOneCircleDiffeomorph B) :=
  Subtype.ext (actualUnitaryOneCircle_mul A B)

theorem unitaryOneCircleDiffeomorph_inv (A : U1) :
    unitaryOneCircleDiffeomorph A⁻¹ = roundCircleInv (unitaryOneCircleDiffeomorph A) :=
  Subtype.ext (unitaryOneEntry_inverse A)

theorem roundCircleMul_contMDiff :
    ContMDiff IPP IP ∞ (fun q : BookUnitPhase × BookUnitPhase => roundCircleMul q.1 q.2) := by
  let e := unitaryOneCircleDiffeomorph
  have h₁ : ContMDiff IPP IP ∞ (fun q : BookUnitPhase × BookUnitPhase => e.symm q.1) :=
    unitaryOneCircle_inverse_contMDiff.comp contMDiff_fst
  have h₂ : ContMDiff IPP IP ∞ (fun q : BookUnitPhase × BookUnitPhase => e.symm q.2) :=
    unitaryOneCircle_inverse_contMDiff.comp contMDiff_snd
  have h : ContMDiff IPP IP ∞ (fun q : BookUnitPhase × BookUnitPhase =>
      e (e.symm q.1 * e.symm q.2)) :=
    unitaryOneCircle_contMDiff.comp (unitaryOne_mul_contMDiff.comp (h₁.prodMk h₂))
  have he : (fun q : BookUnitPhase × BookUnitPhase =>
      e (e.symm q.1 * e.symm q.2)) = fun q => roundCircleMul q.1 q.2 := by
    funext q
    rw [show e (e.symm q.1 * e.symm q.2) =
      roundCircleMul (e (e.symm q.1)) (e (e.symm q.2)) from unitaryOneCircleDiffeomorph_mul _ _,
      e.apply_symm_apply, e.apply_symm_apply]
  exact he ▸ h

theorem roundCircleInv_contMDiff : ContMDiff IP IP ∞ roundCircleInv := by
  let e := unitaryOneCircleDiffeomorph
  have h : ContMDiff IP IP ∞ (e ∘ Inv.inv ∘ e.symm) :=
    unitaryOneCircle_contMDiff.comp (unitaryOne_inv_contMDiff.comp unitaryOneCircle_inverse_contMDiff)
  have he : (e ∘ Inv.inv ∘ e.symm) = roundCircleInv := by
    funext u
    change e (e.symm u)⁻¹ = roundCircleInv u
    rw [show e (e.symm u)⁻¹ = roundCircleInv (e (e.symm u)) from unitaryOneCircleDiffeomorph_inv _,
      e.apply_symm_apply]
  exact he ▸ h

#print axioms unitaryOneEntry_contMDiff
#print axioms unitaryOneEntry_inverse
#print axioms unitaryOne_mul_contMDiff
#print axioms unitaryOne_inv_contMDiff
#print axioms actualUnitaryOneLieGroup
#print axioms unitaryOneCircleDiffeomorph_mul
#print axioms unitaryOneCircleDiffeomorph_inv
#print axioms roundCircleMul_contMDiff
#print axioms roundCircleInv_contMDiff
end CannasHarness.Chapter21ActualUnitaryOneLieGroup

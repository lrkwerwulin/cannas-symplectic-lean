import CannasHarness.Chapter21ActualHW16CentralizerCayleyAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! A genuine open chart on the original subgroup subtype, with smooth
ambient matrix inverse and extendible forward maps. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology
open scoped Matrix Ring Matrix.Norms.Operator ContDiff Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)

def stabilizerMatrix {ξ : H} (A : S[ξ]) : Mat := A.val.val

theorem stabilizerMatrix_inducing (ξ : H) :
    IsInducing (stabilizerMatrix : S[ξ] → Mat) :=
  IsInducing.subtypeVal.comp IsInducing.subtypeVal

theorem stabilizerMatrix_continuous (ξ : H) :
    Continuous (stabilizerMatrix : S[ξ] → Mat) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem stabilizerMatrix_injective (ξ : H) :
    Injective (stabilizerMatrix : S[ξ] → Mat) :=
  Subtype.val_injective.comp Subtype.val_injective

@[simp] theorem stabilizerMatrix_one (ξ : H) : stabilizerMatrix (1:S[ξ]) = 1 := rfl

theorem stabilizerMatrix_mul {ξ : H} (A B : S[ξ]) :
    stabilizerMatrix (A*B) = stabilizerMatrix A * stabilizerMatrix B := rfl

theorem stabilizerMatrix_inv {ξ : H} (A : S[ξ]) :
    stabilizerMatrix A⁻¹ = (stabilizerMatrix A)ᴴ := rfl

def stabilizerCayleySource (ξ : H) : Set S[ξ] := {A | IsUnit (stabilizerMatrix A+1)}
def stabilizerCayleyTarget (ξ : H) : Set K[ξ] := {X | IsUnit (1-X.val)}

theorem stabilizerCayleyIn_smoothAt (X : Mat) (hX : IsUnit (1-X)) :
    ContDiffAt ℝ ∞ stabilizerCayleyIn X := by
  obtain ⟨u,hu⟩ := hX
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : Mat → Mat) (1-X) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  unfold stabilizerCayleyIn
  exact (contDiffAt_const.add contDiffAt_id).mul
    (hi.comp X (contDiffAt_const.sub contDiffAt_id))

theorem stabilizerCayleyOut_smoothAt (A : Mat) (hA : IsUnit (A+1)) :
    ContDiffAt ℝ ∞ stabilizerCayleyOut A := by
  obtain ⟨u,hu⟩ := hA
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : Mat → Mat) (A+1) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  unfold stabilizerCayleyOut
  exact (contDiffAt_id.sub contDiffAt_const).mul
    (hi.comp A (contDiffAt_id.add contDiffAt_const))

def stabilizerToK (ξ : H) (A : S[ξ]) : K[ξ] := by
  classical
  exact if h : A ∈ stabilizerCayleySource ξ then
    ⟨stabilizerCayleyOut (stabilizerMatrix A),stabilizerCayleyOut_mem ξ A h⟩ else 0

def stabilizerFromK (ξ : H) (X : K[ξ]) : S[ξ] := by
  classical
  exact if h : X ∈ stabilizerCayleyTarget ξ then (stabilizerCayleyIn_mem ξ X h).choose else 1

theorem stabilizerToK_val (ξ : H) (A : S[ξ]) (h : A ∈ stabilizerCayleySource ξ) :
    (stabilizerToK ξ A).val = stabilizerCayleyOut (stabilizerMatrix A) := by
  simp [stabilizerToK,h]

theorem stabilizerFromK_val (ξ : H) (X : K[ξ]) (h : X ∈ stabilizerCayleyTarget ξ) :
    stabilizerMatrix (stabilizerFromK ξ X) = stabilizerCayleyIn X.val := by
  rw [stabilizerFromK,dif_pos h]
  exact (stabilizerCayleyIn_mem ξ X h).choose_spec

private theorem stabilizerToK_maps (ξ : H) :
    MapsTo (stabilizerToK ξ) (stabilizerCayleySource ξ) (stabilizerCayleyTarget ξ) := by
  intro A h
  change IsUnit (1-(stabilizerToK ξ A).val)
  rw [stabilizerToK_val ξ A h]
  exact stabilizerCayleyOut_denominator _ h

private theorem stabilizerFromK_maps (ξ : H) :
    MapsTo (stabilizerFromK ξ) (stabilizerCayleyTarget ξ) (stabilizerCayleySource ξ) := by
  intro X h
  change IsUnit (stabilizerMatrix (stabilizerFromK ξ X)+1)
  rw [stabilizerFromK_val ξ X h]
  exact stabilizerCayleyIn_denominator _ h

/-- Both open domains and both inverse characterizations on the exact
inherited subgroup/linear-subspace topologies. -/
def actualStabilizerIdentityCayley (ξ : H) : OpenPartialHomeomorph S[ξ] K[ξ] where
  toFun := stabilizerToK ξ
  invFun := stabilizerFromK ξ
  source := stabilizerCayleySource ξ
  target := stabilizerCayleyTarget ξ
  map_source' := stabilizerToK_maps ξ
  map_target' := stabilizerFromK_maps ξ
  left_inv' := by
    intro A h
    apply stabilizerMatrix_injective ξ
    rw [stabilizerFromK_val ξ _ (stabilizerToK_maps ξ h),stabilizerToK_val ξ A h]
    exact stabilizerCayley_in_out _ h
  right_inv' := by
    intro X h
    apply Subtype.ext
    rw [stabilizerToK_val ξ _ (stabilizerFromK_maps ξ h),stabilizerFromK_val ξ X h]
    exact stabilizerCayley_out_in _ h
  open_source := Units.isOpen.preimage ((stabilizerMatrix_continuous ξ).add continuous_const)
  open_target := Units.isOpen.preimage (continuous_const.sub continuous_subtype_val)
  continuousOn_toFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    refine ContinuousOn.congr (f := fun A : S[ξ] => stabilizerCayleyOut (stabilizerMatrix A))
      (fun A h => ((stabilizerCayleyOut_smoothAt _ h).continuousAt.comp
      (stabilizerMatrix_continuous ξ).continuousAt).continuousWithinAt)
      (fun A h => stabilizerToK_val ξ A h)
  continuousOn_invFun := by
    apply (stabilizerMatrix_inducing ξ).continuousOn_iff.mpr
    refine ContinuousOn.congr (f := fun X : K[ξ] => stabilizerCayleyIn X.val)
      (fun X h => ((stabilizerCayleyIn_smoothAt _ h).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt)
      (fun X h => stabilizerFromK_val ξ X h)

theorem actualStabilizerIdentityCayley_one (ξ : H) :
    (1:S[ξ]) ∈ (actualStabilizerIdentityCayley ξ).source ∧
      actualStabilizerIdentityCayley ξ 1 = 0 := by
  have h : (1:S[ξ]) ∈ stabilizerCayleySource ξ := stabilizerCayley_two_isUnit
  refine ⟨h,Subtype.ext ?_⟩
  change (stabilizerToK ξ 1).val = 0
  rw [stabilizerToK_val ξ _ h,stabilizerMatrix_one]
  simp [stabilizerCayleyOut]

theorem actualStabilizerIdentityCayley_zero (ξ : H) :
    (actualStabilizerIdentityCayley ξ).symm 0 = 1 := by
  rw [← (actualStabilizerIdentityCayley_one ξ).2]
  exact (actualStabilizerIdentityCayley ξ).left_inv (actualStabilizerIdentityCayley_one ξ).1

private def stabilizerKComplement (ξ : H) : Submodule ℝ Mat :=
  (hw16HermitianStabilizerTangent ξ).exists_isCompl.choose

def stabilizerKProjection (ξ : H) : Mat →L[ℝ] K[ξ] :=
  ((hw16HermitianStabilizerTangent ξ).projectionOnto (stabilizerKComplement ξ)
    (hw16HermitianStabilizerTangent ξ).exists_isCompl.choose_spec).toContinuousLinearMap

omit [DecidableEq n] in
theorem stabilizerKProjection_fixed (ξ : H) (X : K[ξ]) :
    stabilizerKProjection ξ X.val = X :=
  (hw16HermitianStabilizerTangent ξ).projectionOnto_apply_left
    (hw16HermitianStabilizerTangent ξ).exists_isCompl.choose_spec X

def stabilizerCayleyAmbientRead (ξ : H) (A : Mat) : K[ξ] :=
  stabilizerKProjection ξ (stabilizerCayleyOut A)

theorem stabilizerCayleyAmbientRead_smoothAt (ξ : H) (A : Mat) (hA : IsUnit (A+1)) :
    ContDiffAt ℝ ∞ (stabilizerCayleyAmbientRead ξ) A :=
  (stabilizerKProjection ξ).contDiff.contDiffAt.comp A (stabilizerCayleyOut_smoothAt A hA)

theorem actualStabilizerIdentityCayley_read (ξ : H) (A : S[ξ])
    (hA : A ∈ (actualStabilizerIdentityCayley ξ).source) :
    actualStabilizerIdentityCayley ξ A = stabilizerCayleyAmbientRead ξ (stabilizerMatrix A) := by
  change stabilizerToK ξ A = stabilizerKProjection ξ (stabilizerCayleyOut (stabilizerMatrix A))
  rw [← stabilizerToK_val ξ A hA,stabilizerKProjection_fixed]

theorem actualStabilizerCayley_inverse_smoothAt (ξ : H) (X : K[ξ])
    (hX : X ∈ (actualStabilizerIdentityCayley ξ).target) :
    ContDiffAt ℝ ∞ (fun Y : K[ξ] =>
      stabilizerMatrix ((actualStabilizerIdentityCayley ξ).symm Y)) X := by
  have h := (stabilizerCayleyIn_smoothAt X.val hX).comp X
    (hw16HermitianStabilizerTangent ξ).subtypeL.contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(actualStabilizerIdentityCayley ξ).open_target.mem_nhds hX] with Y hY
  exact stabilizerFromK_val ξ Y hY

#print axioms actualStabilizerIdentityCayley
#print axioms actualStabilizerIdentityCayley_one
#print axioms actualStabilizerIdentityCayley_read
#print axioms actualStabilizerCayley_inverse_smoothAt

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer

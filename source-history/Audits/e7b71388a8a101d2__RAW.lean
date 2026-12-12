import CannasHarness.Chapter21ActualHW16SpectralFlagAmbientSmooth
import Mathlib.Tactic.NormNum

/-! Independent finite witnesses: concrete diagonal rank-two repeated blocks
and the actual simple-spectrum orthogonal eigenlines. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

namespace CannasHW16FlagsRAW

local notation "M4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "U4" => Matrix.unitaryGroup (Fin 4) ℂ
local notation "H4" => selfAdjoint M4
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

def mixed (i : Fin 4) : ℝ := if i.val < 2 then 0 else 1

def zeroValue : Set.range mixed := ⟨0,⟨0,by norm_num [mixed]⟩⟩
def oneValue : Set.range mixed := ⟨1,⟨3,by norm_num [mixed]⟩⟩

def blockFlag := hw16SpectralFlag_ofUnitary mixed (1 : U4)

/-- The projection matrices for this genuine fixed-spectrum point are the two
different actual coordinate blocks, not a four-torus assumption. -/
theorem rawRepeatedBlocks :
    (blockFlag.projector zeroValue : M4) 0 0 = 1 ∧
    (blockFlag.projector zeroValue : M4) 3 3 = 0 ∧
    (blockFlag.projector oneValue : M4) 3 3 = 1 := by
  have h (r : Set.range mixed) (i : Fin 4) :
      (blockFlag.projector r : M4) i i = (hw16FlagEigenIndicator mixed r i : ℂ) := by
    change ((((1:U4) • hw16FlagBlockDiagonal mixed r : H4) : M4)) i i = _
    rw [one_smul]
    exact Matrix.diagonal_apply_eq _ _
  rw [h,h,h]
  norm_num [hw16FlagEigenIndicator,zeroValue,oneValue,mixed]

def rawRepeatedFlagDiffeomorphism :
    letI := hw16SpectralFlagNativeChartedSpace mixed
    letI := hw16OrbitNativeChartedSpace (hw16RealDiagonal mixed)
    Diffeomorph 𝓘(ℝ,hw16SpectralFlagModel mixed) 𝓘(ℝ,hw16SpectralFlagModel mixed)
      (Hw16OrthogonalSpectralFlag mixed) (hw16SpectralFlagOrbit mixed) ∞ :=
  homework16_4_orthogonalFlag_nativeDiffeomorph mixed

theorem rawRepeatedAmbientAtlas :
    ContDiffOn ℝ ∞ (fun x => ((hw16SpectralFlagNativeChart mixed blockFlag).symm x).projector)
      (hw16SpectralFlagNativeChart mixed blockFlag).target :=
  hw16SpectralFlag_nativeProjectorChart_smooth mixed blockFlag

local notation "M3" => Matrix (Fin 3) (Fin 3) ℂ
local notation "H3" => selfAdjoint M3

def simple (i : Fin 3) : ℝ := i.val

/-- The actual simple eigenvalue spaces are lines and every pair of distinct
ones is orthogonal for the literal standard Hermitian inner product. -/
theorem rawSimpleActualOrthogonalEigenlines (ξ : hw16HermitianFixedSpectrum simple)
    {r s : Set.range simple} (hrs : r ≠ s) :
    Module.finrank ℂ (hw16ActualEigenspace ((ξ:H3):M3) ((r.val:ℝ):ℂ)) = 1 ∧
    ∀ x y : Fin 3 → ℂ, x ∈ hw16ActualEigenspace ((ξ:H3):M3) ((r.val:ℝ):ℂ) →
      y ∈ hw16ActualEigenspace ((ξ:H3):M3) ((s.val:ℝ):ℂ) →
      inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin 3)) (WithLp.toLp 2 y) = 0 := by
  constructor
  · apply homework16_4_simpleSpectrum_literal_eigenlines simple _ ξ r
    intro i j h
    apply Fin.ext
    change (i.val:ℝ) = (j.val:ℝ) at h
    exact_mod_cast h
  · intro x y hx hy
    let Q := (homework16_4_fixedSpectrum_orthogonalFlagEquiv simple).symm ξ
    exact Q.subspaces_pairwise_orthogonal hrs
      ((homework16_4_fixedSpectrum_flag_subspace simple ξ r).symm ▸ hx)
      ((homework16_4_fixedSpectrum_flag_subspace simple ξ s).symm ▸ hy)

#print axioms rawRepeatedBlocks
#print axioms rawRepeatedFlagDiffeomorphism
#print axioms rawRepeatedAmbientAtlas
#print axioms rawSimpleActualOrthogonalEigenlines
end CannasHW16FlagsRAW

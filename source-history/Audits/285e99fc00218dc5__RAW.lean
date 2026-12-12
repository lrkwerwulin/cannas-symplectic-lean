import CannasHarness.Chapter21ActualHW16ProjectiveOrbitDiffeomorph
import Mathlib.Tactic.NormNum

/-! Independent witness in dimension three. The ordinary projective quotient
has two complex affine coordinates. Signed a-b is tested with a<b. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

namespace CannasHW16ProjectiveRAW

local notation "M" => Matrix (Fin 3) (Fin 3) ℂ
local notation "U" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "H" => selfAdjoint M
local notation "V" => Fin 3 → ℂ
local notation "P" => Projectivization ℂ V
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem rawScalarOrbitSingleton :
    hw16HermitianFixedSpectrum (fun _ : Fin 3 => (7:ℝ)) =
      {hw16RealDiagonal (fun _ : Fin 3 => (7:ℝ))} :=
  homework16_4_constantSpectrum_eq_singleton 7

def rawProjectiveCP2 :
    letI := hw16ProjectiveAffineChartedSpace (0:Fin 3)
    letI := hw16OrbitNativeChartedSpace (hw16OneOutlierBase (0:Fin 3) 0 2)
    Diffeomorph 𝓘(ℝ,hw16ProjectiveModel (0:Fin 3))
      𝓘(ℝ,hw16LiftableOrbitVelocities (hw16OneOutlierBase (0:Fin 3) 0 2))
      P (hw16OneOutlierNativeOrbit (0:Fin 3) 0 2) ∞ :=
  homework16_4_oneOutlier_projectiveDiffeomorph (0:Fin 3) 0 2 (by norm_num)

theorem rawSpecialRankOneNegativeGap :
    hw16ProjectiveSpectralDenominator (0:Fin 3) 2
      (hw16OneOutlierAffineProjection 0 2 (Pi.single (0:Fin 3) (1:ℂ))) = -2 := by
  have hE : hw16ProjectiveEnergy (Pi.single (0:Fin 3) (1:ℂ)) = 1 := by
    unfold hw16ProjectiveEnergy
    rw [Finset.sum_eq_single (0:Fin 3)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  rw [hw16ProjectiveSpectralDenominator_affine,hE]
  norm_num

def rawImaginaryLine (i : Fin 3) : ℂ := if i = 0 then 1 else Complex.I

theorem rawGenuineInverseRatio :
    hw16ProjectiveSpectralRead (0:Fin 3) 0 2
      (hw16OneOutlierAffineProjection 0 2 rawImaginaryLine)
      ⟨1,by decide⟩ = Complex.I := by
  have hp : rawImaginaryLine 0 ≠ 0 := by simp [rawImaginaryLine]
  have hv : rawImaginaryLine ≠ 0 := fun h => hp (congrFun h 0)
  rw [hw16ProjectiveSpectralRead_affine _ _ 0 2 (by norm_num) _ hv hp]
  simp [hw16ProjectiveAffineRead,rawImaginaryLine,show (1:Fin 3) ≠ 0 by decide]

theorem rawLineAndHyperplane (x : V) :
    let v := rawImaginaryLine
    (x ∈ hw16ActualEigenspace (hw16OneOutlierAffineProjection 0 2 v : M) (0:ℂ) ↔
      ∃ c : ℂ, x = c • v) ∧
    (x ∈ hw16ActualEigenspace (hw16OneOutlierAffineProjection 0 2 v : M) (2:ℂ) ↔
      inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3)) (WithLp.toLp 2 x) = 0) := by
  have hp : rawImaginaryLine 0 ≠ 0 := by simp [rawImaginaryLine]
  have hv : rawImaginaryLine ≠ 0 := fun h => hp (congrFun h 0)
  exact ⟨homework16_4_outlier_eigenspace_is_line 0 2 (by norm_num) _ x hv,
    homework16_4_repeated_eigenspace_is_hyperplane 0 2 (by norm_num) _ x hv⟩

#print axioms rawScalarOrbitSingleton
#print axioms rawProjectiveCP2
#print axioms rawSpecialRankOneNegativeGap
#print axioms rawGenuineInverseRatio
#print axioms rawLineAndHyperplane
end CannasHW16ProjectiveRAW

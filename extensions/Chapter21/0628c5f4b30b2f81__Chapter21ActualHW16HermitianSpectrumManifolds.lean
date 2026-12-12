import CannasHarness.Chapter21ActualHW16HermitianFixedSpectrumOrbit
import CannasHarness.Chapter21ActualHW16HermitianBlockStabilizer
import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeManifold
import Mathlib.Analysis.Complex.Circle

/-! The fixed-spectrum manifold inherits the already established actual orbit atlas.
Its stabilizer at every point is the repeated-eigenvalue product, and the simple
diagonal stabilizer is exactly the full torus of unit-modulus diagonal entries. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem homework16_1_fixedSpectrum_stabilizerBlocks (ls : ι → ℝ) {ξ : H}
    (hξ : ξ ∈ hw16HermitianFixedSpectrum ls) :
    ∃ A : U, A • hw16RealDiagonal ls = ξ ∧
      Nonempty (hw16SpectralUnitaryBlocks ls ≃* hw16HermitianStabilizer ξ) := by
  rw [homework16_1_fixedSpectrum_eq_actualUnitaryOrbit] at hξ
  obtain ⟨A,hA⟩ := hξ
  exact ⟨A,hA,⟨(homework16_1_realDiagonal_stabilizerBlocks ls).trans
    (hw16HermitianStabilizer_conjugation hA)⟩⟩

private def hw16TransportNativeOrbitAtlas (ξ : H) (S : Set H)
    (hS : S = MulAction.orbit U ξ) :
    { c : ChartedSpace (hw16LiftableOrbitVelocities ξ) S //
      letI := c; IsManifold 𝓘(ℝ,hw16LiftableOrbitVelocities ξ) ∞ S } := by
  subst S
  exact ⟨hw16OrbitNativeChartedSpace ξ,homework16_3_actual_orbit_isManifold ξ⟩

/-- Same accepted native atlas, transported to the literal fixed-spectrum subset. -/
def homework16_1_fixedSpectrum_manifold (ls : ι → ℝ) :
    { c : ChartedSpace (hw16LiftableOrbitVelocities (hw16RealDiagonal ls))
          (hw16HermitianFixedSpectrum ls) //
      letI := c
      IsManifold 𝓘(ℝ,hw16LiftableOrbitVelocities (hw16RealDiagonal ls)) ∞
        (hw16HermitianFixedSpectrum ls) } :=
  hw16TransportNativeOrbitAtlas _ _ (homework16_1_fixedSpectrum_eq_actualUnitaryOrbit ls)

theorem homework16_1_fixedSpectrum_compact (ls : ι → ℝ) :
    IsCompact (hw16HermitianFixedSpectrum ls) := by
  rw [homework16_1_fixedSpectrum_eq_actualUnitaryOrbit]
  exact hw16ActualHermitianOrbit_compact _

private theorem hw16CircleUnit_iff (z : ℂ) : z * star z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,Complex.ofReal_inj]
  constructor
  · intro h
    exact (sq_eq_sq₀ (norm_nonneg z) (zero_le_one : (0:ℝ) ≤ 1)).mp (by simpa using h)
  · intro h
    simp [h]

omit [Fintype ι] in
private theorem hw16ConjTranspose_diagonal (d : ι → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

private theorem hw16Diagonal_mem_unitaryGroup_iff (d : ι → ℂ) :
    Matrix.diagonal d ∈ U ↔ ∀ i, ‖d i‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,hw16ConjTranspose_diagonal,
    Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun i => d i * star (d i)) = Matrix.diagonal (fun _ => 1) ↔ _
  constructor
  · intro h i
    apply (hw16CircleUnit_iff (d i)).mp
    simpa only [Matrix.diagonal_apply_eq] using congrArg (fun A : M => A i i) h
  · intro h
    apply congrArg Matrix.diagonal
    funext i
    exact (hw16CircleUnit_iff (d i)).mpr (h i)

private theorem hw16SimpleStabilizer_diagonal (ls : ι → ℝ) (hls : Function.Injective ls)
    (A : hw16HermitianStabilizer (hw16RealDiagonal ls)) :
    Matrix.diagonal (fun i => ((A:U):M) i i) = ((A:U):M) := by
  ext i j
  by_cases h : i = j
  · subst j
    exact Matrix.diagonal_apply_eq _ _
  · rw [Matrix.diagonal_apply_ne _ h]
    exact ((homework16_1_realDiagonal_stabilizer_entries ls A).mp A.property i j
      (fun hh => h (hls hh))).symm

private def hw16DiagonalCircleStabilizer (ls : ι → ℝ) (d : ι → Circle) :
    hw16HermitianStabilizer (hw16RealDiagonal ls) := by
  let A : M := Matrix.diagonal (fun i => (d i : ℂ))
  have hA : A ∈ U := (hw16Diagonal_mem_unitaryGroup_iff _).mpr fun i => Circle.norm_coe (d i)
  exact ⟨⟨A,hA⟩,(homework16_1_realDiagonal_stabilizer_entries ls ⟨A,hA⟩).mpr fun i j hij =>
    Matrix.diagonal_apply_ne _ (fun he => hij (congrArg ls he))⟩

/-- The simple-spectrum diagonal stabilizer is the literal circle torus, with
the map given by the diagonal embedding and the inverse by reading its entries. -/
def homework16_1_simpleSpectrum_diagonal_torus (ls : ι → ℝ) (hls : Function.Injective ls) :
    (ι → Circle) ≃* hw16HermitianStabilizer (hw16RealDiagonal ls) where
  toFun := hw16DiagonalCircleStabilizer ls
  invFun A i := ⟨((A:U):M) i i,mem_sphere_zero_iff_norm.mpr
    ((hw16Diagonal_mem_unitaryGroup_iff (fun j : ι => ((A:U):M) j j)).mp (by
      rw [hw16SimpleStabilizer_diagonal ls hls A]
      exact (A:U).property) i)⟩
  left_inv d := by
    funext i
    apply Circle.ext
    exact Matrix.diagonal_apply_eq _ _
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    exact hw16SimpleStabilizer_diagonal ls hls A
  map_mul' d e := by
    apply Subtype.ext
    apply Subtype.ext
    change Matrix.diagonal (fun i => (d i : ℂ) * (e i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (e i : ℂ))
    exact (Matrix.diagonal_mul_diagonal _ _).symm

#print axioms homework16_1_fixedSpectrum_stabilizerBlocks
#print axioms homework16_1_fixedSpectrum_manifold
#print axioms homework16_1_fixedSpectrum_compact
#print axioms homework16_1_simpleSpectrum_diagonal_torus
end CannasHarness.Smooth.Ch21HW16

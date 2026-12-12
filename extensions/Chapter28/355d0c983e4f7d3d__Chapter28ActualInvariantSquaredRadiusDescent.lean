import CannasHarness.Chapter28FiniteComplexBoundaryPhase
import CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteSquaredRadiusDerivative
open CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase

variable {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "RP" => RadiusProduct I X
local notation "CP" => ComplexRadiusProduct I X

/-- Restrict a genuine invariant function to the positive-axis
section of the literal finite squared radii. No extension at walls
or choice of angle for the final descended function occurs. -/
def actualInvariantSquaredRadiusDescent (F : CP→Y) (q : RP) : Y :=
  F (finiteComplexRealEmbed (finiteSignedSqrt q))

/-- On the honest finite half box the invariant coefficient is
actually C∞ within, jointly with all free real parameters. -/
theorem actualInvariantSquaredRadiusDescent_contDiffOn [Fintype I] [DecidableEq I] [CompleteSpace Y]
    (F : CP→Y) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
    (hF : ContDiffOn ℝ ∞ F (finiteComplexDiskBox U r))
    (hInv : ∀ p∈finiteComplexDiskBox U r,∀t : I→Circle,F (p.1,finiteCircleRotate t p.2)=F p) :
    ContDiffOn ℝ ∞ (actualInvariantSquaredRadiusDescent F) (finiteHalfSquaredRadiusBox U r) := by
  let f : RP→Y := F ∘ finiteComplexRealEmbed
  have hM : MapsTo (finiteComplexRealEmbed (ι:=I) (X:=X))
      (finiteSignedRadiusBox U r) (finiteComplexDiskBox U r) :=
    fun z hz↦finiteComplexRealEmbed_mem U r z hz
  have hC : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox U r) :=
    hF.comp finiteComplexRealEmbed_contDiff.contDiffOn hM
  have hEven (j : I) (z : RP) (hz : z∈finiteSignedRadiusBox U r) :
      f (radiusBoxFlip X j z)=f z := by
    change F (finiteComplexRealEmbed (radiusBoxFlip X j z))=F (finiteComplexRealEmbed z)
    rw [finiteComplexRealEmbed_flip]
    exact hInv (finiteComplexRealEmbed z) (hM hz) (finiteCircleFlip j)
  exact finiteBoxSqrtDescend_contDiffOn U hU r hr f hC hEven

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- Genuine reconstruction at every original point, including zero
complex inputs. The angular phase is constructed only to verify
the orbit identity, not supplied to the descended function. -/
theorem actualInvariantSquaredRadiusDescent_reconstruct
    (F : CP→Y) (U : Set X) (r : ℝ) (hr : 0<r)
    (hInv : ∀ p∈finiteComplexDiskBox U r,∀t : I→Circle,F (p.1,finiteCircleRotate t p.2)=F p)
    (p : CP) (hp : p∈finiteComplexDiskBox U r) :
    actualInvariantSquaredRadiusDescent F (finiteComplexSquaredRadius p)=F p := by
  let s : RP := (p.1,fun j↦‖p.2 j‖)
  have hs : s∈finiteSignedRadiusBox U r := by
    refine ⟨hp.1,?_⟩
    intro j hj
    exact ⟨(neg_lt_zero.mpr hr).trans_le (norm_nonneg _),hp.2 j hj⟩
  have hS : finiteSignedSqrt (finiteComplexSquaredRadius p)=s := by
    apply Prod.ext
    · rfl
    · funext j
      change Real.sqrt (‖p.2 j‖^2)=‖p.2 j‖
      rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  let t : I→Circle := fun j↦Circle.exp (Complex.arg (p.2 j))
  have ht (j : I) : (t j:ℂ)*(‖p.2 j‖:ℂ)=p.2 j := by
    dsimp only [t]
    rw [Circle.coe_exp,mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (p.2 j)
  have hPe : (p.1,finiteCircleRotate t (finiteComplexRealEmbed s).2)=p := by
    apply Prod.ext
    · rfl
    · funext j
      exact ht j
  have h := hInv (finiteComplexRealEmbed s) (finiteComplexRealEmbed_mem U r s hs) t
  rw [show ((finiteComplexRealEmbed s).1,finiteCircleRotate t (finiteComplexRealEmbed s).2)=p from hPe] at h
  change F (finiteComplexRealEmbed (finiteSignedSqrt (finiteComplexSquaredRadius p)))=F p
  rw [hS]
  exact h.symm
end CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent

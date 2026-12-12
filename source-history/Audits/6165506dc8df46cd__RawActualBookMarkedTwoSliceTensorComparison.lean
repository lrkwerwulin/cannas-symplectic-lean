import CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
namespace RawActualBookMarkedTwoSliceTensorComparison
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison

def signedColumns (i:Fin 2) (_:Unit) : ℤ := if i=0 then -2 else 5

theorem actual_two_signed_columns (r:ℝ) :
    integerTorusHom (fun n i↦signedColumns i n) (fun _ :Fin 2↦Circle.exp (2*Real.pi*r)) ()=
      Circle.exp (2*Real.pi*(3*r)) := by
  have h := congrArg (fun f:Unit→Circle↦f ()) (actualIntegerBookDiagonalPeriod_eq signedColumns r)
  rw [h]
  change Circle.exp (2*Real.pi*(r*actualBookMarkedDiagonalPeriod signedColumns ()))=_
  have hSum : actualBookMarkedDiagonalPeriod signedColumns ()=3 := by
    norm_num [actualBookMarkedDiagonalPeriod,signedColumns,Fin.sum_univ_two]
  rw [hSum,mul_comm r (3:ℝ)]

abbrev P := ℝ×ℝ
def xy : P→L[ℝ]P→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
def yx : P→L[ℝ]P→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem actual_distinct_bilinears_equal_local_diagonals :
    xy≠yx ∧ actualQuadraticSymmetricPair xy=actualQuadraticSymmetricPair yx := by
  constructor
  · intro h
    have hval := congrArg (fun A:P→L[ℝ]P→L[ℝ]ℝ↦A (1,0) (0,1)) h
    change (1:ℝ)*1=0*0 at hval
    norm_num at hval
  · apply actualQuadraticSymmetricPair_eq_of_localDiagonal (Metric.ball (0:P) 1) Metric.isOpen_ball
      (Metric.mem_ball_self Real.zero_lt_one)
    intro w _
    change w.1*w.2=w.2*w.1
    exact mul_comm _ _

#print axioms actualIntegerBookDiagonalPeriod_eq
#print axioms actualBookMarkedDiagonalPeriod_eq
#print axioms actualQuadraticSymmetricPair_eq_of_localDiagonal
#print axioms actualBookMarkedTwoSliceTensor_eq
#print axioms actual_two_signed_columns
#print axioms actual_distinct_bilinears_equal_local_diagonals
end RawActualBookMarkedTwoSliceTensorComparison

import CannasHarness.Chapter28ActualAxisMomentFactor
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3800000
noncomputable section
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualAxisFactorInvariance
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualComplexAxisArea
open CannasHarness.Chapter28ActualAxisMomentFactor

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "I" => Icc (0:ℝ) 1

/-- Genuine rotation preserves this oriented complex-axis area, including
when the axis in the ambient space has any linear scale. -/
theorem actualComplexAxis_rotation_area (A:A₂) (e:ℂ→L[ℝ]E) (c:ℂ) :
    A ![e (c*1),e (c*Complex.I)]=Complex.normSq c*A ![e 1,e Complex.I] := by
  rw [mul_one,mul_comm c Complex.I,actualRadialTwoForm_swap A (e (Complex.I*c)) (e c),
    actualComplexAxis_rotated_radial,neg_mul,neg_neg]

/-- The actual coefficient is invariant even at collapsed coordinates:
the original conjugacy intertwines the coordinate line, and the exact
signed two-form preserves the oriented area under the true unit phase.
No quotient, continuity extension or nonvanishing coordinates assumed. -/
theorem actualAxisMomentCoefficient_invariant
    (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ) (A:E→A₂)
    (D:Set E) (hAxis:∀x∈D,∀t∈I,actualMomentAxisLine e d (x,t)∈D)
    (T:E≃L[ℝ]E) (c:ℂ) (hc:Complex.normSq c=1)
    (he:∀z:ℂ,T (e z)=e (c*z)) (hd:∀x:E,d (T x)=c*d x)
    (hA:∀x∈D,∀u v:E,(A (T x)) ![T u,T v]=(A x) ![u,v])
    {x:E} (hx:x∈D) :
    actualAxisMomentCoefficient e d k A (T x)=actualAxisMomentCoefficient e d k A x := by
  unfold actualAxisMomentCoefficient
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈I := by rwa [uIcc_of_le zero_le_one] at ht
  let y := actualMomentAxisLine e d (x,t)
  have hh : actualMomentAxisLine e d (T x,t)=T y := by
    simp only [y,actualMomentAxisLine,map_add,map_sub,map_smul,he,hd]
  change k*t*(A (actualMomentAxisLine e d (T x,t))) ![e 1,e Complex.I]=k*t*(A y) ![e 1,e Complex.I]
  rw [hh]
  have heq := hA y (hAxis x hx t ht') (e 1) (e Complex.I)
  rw [he,he,actualComplexAxis_rotation_area,hc,one_mul] at heq
  rw [heq]

/-- A positive original angular speed and positive actual center
tensor force the coefficient to be positive on an actual open spatial
neighborhood. The square root therefore needs no closed-boundary
smoothness assertion. -/
theorem exists_actualPositiveAxisNeighborhood
    (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ) (A:E→A₂)
    (D:Set E) (hCl:IsClosed D) (hCv:Convex ℝ D) (h0:(0:E)∈interior D)
    (hA:ContDiffOn ℝ ∞ A D) (hAxis:∀x∈D,∀t∈I,actualMomentAxisLine e d (x,t)∈D)
    (hk:0<k) (hform:0<(A 0) ![e 1,e Complex.I]) :
    ∃ U:Set E,IsOpen U ∧ (0:E)∈U ∧ U⊆interior D ∧
      (∀ x∈U, 0<actualAxisMomentCoefficient e d k A x) ∧
      ContDiffOn ℝ ∞ (fun x↦Real.sqrt (actualAxisMomentCoefficient e d k A x)) U := by
  let q := actualAxisMomentCoefficient e d k A
  have hq : ContDiffOn ℝ ∞ q (interior D) :=
    (actualAxisMomentCoefficient_smooth e d k A D hCl hCv ⟨0,h0⟩ hA hAxis).mono interior_subset
  let U := interior D ∩ q ⁻¹' Ioi (0:ℝ)
  have hopen : IsOpen U := hq.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have hq0 : 0<q 0 := by
    change 0<actualAxisMomentCoefficient e d k A 0
    rw [actualAxisMomentCoefficient_center]
    exact mul_pos (half_pos hk) hform
  refine ⟨U,hopen,⟨h0,hq0⟩,inter_subset_left,fun _ hx↦hx.2,?_⟩
  intro x hx
  exact ((Real.contDiffAt_sqrt hx.2.ne').comp x
    ((hq x hx.1).contDiffAt (isOpen_interior.mem_nhds hx.1))).contDiffWithinAt

#print axioms actualComplexAxis_rotation_area
#print axioms actualAxisMomentCoefficient_invariant
#print axioms exists_actualPositiveAxisNeighborhood
end CannasHarness.Chapter28ActualAxisFactorInvariance

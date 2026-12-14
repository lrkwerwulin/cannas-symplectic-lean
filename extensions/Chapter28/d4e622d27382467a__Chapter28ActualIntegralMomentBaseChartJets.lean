import CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualIntegralMomentBaseChartJets
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z]

/-- The real axes are the transported columns of the supplied
primitive integral frame in the actual one common lattice A.
The pointed germ is read on the literal original moment range. -/
structure ActualIntegralMomentBaseMark (A : Z →ₗ[ℤ] E) (P : Set E) (p : E) (ι : Type*) where
  integerFrame : Module.Basis ι ℤ Z
  physicalFrame : Module.Basis ι ℝ E
  physical_axes : ∀ i, A (integerFrame i) = physicalFrame i
  literalGerm : ActualFullInwardVertexGerm P p physicalFrame

section Chart
variable [Fintype ι]

def actualMomentBaseChartLinearPart (R : Module.Basis ι ℝ E) : (ι → ℝ) ≃L[ℝ] E :=
  R.equivFun.symm.toContinuousLinearEquiv

def actualMomentBaseAffineChart (p : E) (R : Module.Basis ι ℝ E) : (ι → ℝ) ≃ₜ E :=
  (actualMomentBaseChartLinearPart R).toHomeomorph.trans (Homeomorph.addLeft p)

theorem actualMomentBaseAffineChart_apply (p : E) (R : Module.Basis ι ℝ E) (x : ι → ℝ) :
    actualMomentBaseAffineChart p R x = p+actualMomentBaseChartLinearPart R x :=
  rfl

theorem actualMomentBaseAffineChart_hasFDerivAt (p : E) (R : Module.Basis ι ℝ E) (x : ι → ℝ) :
    HasFDerivAt (actualMomentBaseAffineChart p R)
      (actualMomentBaseChartLinearPart R).toContinuousLinearMap x := by
  change HasFDerivAt (fun u : ι → ℝ => p+actualMomentBaseChartLinearPart R u)
    (actualMomentBaseChartLinearPart R).toContinuousLinearMap x
  exact (actualMomentBaseChartLinearPart R).toContinuousLinearMap.hasFDerivAt.const_add p

theorem actualMomentBaseChartLinearPart_axis (R : Module.Basis ι ℝ E) (i : ι) :
    actualMomentBaseChartLinearPart R (Pi.basisFun ℝ ι i) = R i := by
  classical
  change R.equivFun.symm (Pi.basisFun ℝ ι i) = R i
  apply R.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  rw [R.equivFun_self,Pi.basisFun_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h,Ne.symm h]

theorem actualMomentBaseAffineChart_literal_orthant
    {P : Set E} {p : E} (R : Module.Basis ι ℝ E) (hG : ActualFullInwardVertexGerm P p R) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ (0 : ι → ℝ) ∈ U ∧
      ∀ u ∈ U, actualMomentBaseAffineChart p R u ∈ P ↔ ∀ i : ι, 0 ≤ u i := by
  obtain ⟨r,hr,h⟩ := hG
  let D := actualMomentBaseChartLinearPart R
  let U := D ⁻¹' Metric.ball (0 : E) r
  refine ⟨U,Metric.isOpen_ball.preimage D.continuous,?_,?_⟩
  · change D 0 ∈ Metric.ball (0 : E) r
    rw [map_zero]
    exact Metric.mem_ball_self hr
  · intro u hu
    have hc : ∀ i : ι, R.repr (D u) i = u i := by
      intro i
      change R.equivFun (R.equivFun.symm u) i = u i
      rw [LinearEquiv.apply_symm_apply]
    rw [actualMomentBaseAffineChart_apply]
    exact (h (D u) hu).trans (by simp only [hc])

theorem actualIntegralMomentBaseMark_derivative_carries_lattice_axis
    {A : Z →ₗ[ℤ] E} {P : Set E} {p : E} (g : ActualIntegralMomentBaseMark A P p ι)
    (i : ι) :
    fderiv ℝ (actualMomentBaseAffineChart p g.physicalFrame) 0 (Pi.basisFun ℝ ι i) =
      A (g.integerFrame i) := by
  rw [(actualMomentBaseAffineChart_hasFDerivAt p g.physicalFrame 0).fderiv]
  exact (actualMomentBaseChartLinearPart_axis g.physicalFrame i).trans (g.physical_axes i).symm
end Chart

#print axioms actualMomentBaseAffineChart_apply
#print axioms actualMomentBaseAffineChart_hasFDerivAt
#print axioms actualMomentBaseChartLinearPart_axis
#print axioms actualMomentBaseAffineChart_literal_orthant
#print axioms actualIntegralMomentBaseMark_derivative_carries_lattice_axis
end CannasHarness.Chapter28ActualIntegralMomentBaseChartJets

import CannasHarness.HW20ActualRowGrassmannGraphChange
import Mathlib.Analysis.Analytic.Constructions

/-! Both literal HW20(1) fractional changes are holomorphic on their
actual denominator opens, in their separately oriented complex matrix
variables, hence real analytic. The adjoint itself is not claimed
complex analytic. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable section
open Function Set Topology
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeAnalytic

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange

private theorem matrix_entry_analytic {p q : Type*} [Fintype p] [Fintype q]
    (i : p) (j : q) (X : Matrix p q ℂ) :
    AnalyticAt ℂ (fun T : Matrix p q ℂ ↦ T i j) X := by
  let P : Matrix p q ℂ →L[ℂ] (q → ℂ) := ContinuousLinearMap.proj i
  let Q : (q → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact (Q.comp P).analyticAt X

private theorem matrix_at_analytic {p q E : Type*} [Fintype p] [Fintype q]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Matrix p q ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun t ↦ f t i j) x) : AnalyticAt ℂ f x := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact h i j

private theorem matrix_add_analytic {p q E : Type*} [Fintype p] [Fintype q]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → Matrix p q ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t ↦ f t + g t) x :=
  hf.add hg

private theorem matrix_mul_analytic {p q r E : Type*}
    [Fintype p] [Fintype q] [Fintype r] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Matrix p q ℂ} {g : E → Matrix q r ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t ↦ f t * g t) x := by
  apply matrix_at_analytic
  intro i j
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((matrix_entry_analytic i k (f x)).comp hf).mul ((matrix_entry_analytic k j (g x)).comp hg)

private theorem matrix_det_analytic {p E : Type*} [Fintype p] [DecidableEq p]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Matrix p p ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun t ↦ f t i j) x) :
    AnalyticAt ℂ (fun t ↦ (f t).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ h (σ i) i)

private theorem matrix_adjugate_analytic {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix p p ℂ) : AnalyticAt ℂ (Matrix.adjugate : Matrix p p ℂ → Matrix p p ℂ) X := by
  apply matrix_at_analytic
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply matrix_det_analytic
  intro a b
  simp_rw [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact matrix_entry_analytic a b X

private theorem matrix_inv_analytic {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix p p ℂ) (hX : X.det ≠ 0) :
    AnalyticAt ℂ (Inv.inv : Matrix p p ℂ → Matrix p p ℂ) X := by
  have he : (Inv.inv : Matrix p p ℂ → Matrix p p ℂ) = fun Z ↦ Z.det⁻¹ • Z.adjugate := by
    funext Z
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [he]
  exact ((matrix_det_analytic (f := id) (fun i j ↦ matrix_entry_analytic i j X)).inv hX).smul
    (matrix_adjugate_analytic X)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => Matrix Jidx ι ℂ

private theorem actualRowChangeRows_analytic (A : Z) (K : W) :
    AnalyticAt ℂ (actualRowChangeRows A) K := by
  unfold actualRowChangeRows
  exact matrix_add_analytic analyticAt_const (matrix_mul_analytic analyticAt_id analyticAt_const)

private theorem actualRowChangePivot_analytic (A C : Z) (K : W) :
    AnalyticAt ℂ (actualRowChangePivot A C) K := by
  unfold actualRowChangePivot
  exact matrix_mul_analytic (actualRowChangeRows_analytic A K) analyticAt_const

private theorem actualRowChangeNumerator_analytic (A C : Z) (K : W) :
    AnalyticAt ℂ (actualRowChangeNumerator A C) K := by
  unfold actualRowChangeNumerator
  exact matrix_mul_analytic (actualRowChangeRows_analytic A K) analyticAt_const

private theorem actualColumnChangePivot_analytic (A C : Z) (L : V) :
    AnalyticAt ℂ (actualColumnChangePivot A C) L := by
  change AnalyticAt ℂ (fun T : V ↦ actualColumnChangePivot A C T) L
  simp_rw [actualColumnChangePivot_formula]
  exact matrix_mul_analytic analyticAt_const
    (matrix_add_analytic analyticAt_const (matrix_mul_analytic analyticAt_const analyticAt_id))

private theorem actualColumnChangeNumerator_analytic (A C : Z) (L : V) :
    AnalyticAt ℂ (actualColumnChangeNumerator A C) L := by
  change AnalyticAt ℂ (fun T : V ↦ actualColumnChangeNumerator A C T) L
  simp_rw [actualColumnChangeNumerator_formula]
  exact matrix_mul_analytic analyticAt_const
    (matrix_add_analytic analyticAt_const (matrix_mul_analytic analyticAt_const analyticAt_id))

theorem actualRowGraphChangeDomain_open (A C : Z) :
    IsOpen (actualRowGraphChangeDomain A C) := by
  have h : Continuous (actualRowChangePivot A C) :=
    continuous_iff_continuousAt.mpr fun K ↦ (actualRowChangePivot_analytic A C K).continuousAt
  exact isOpen_ne_fun h.matrix_det continuous_const

theorem actualColumnGraphChangeDomain_open (A C : Z) :
    IsOpen (actualColumnGraphChangeDomain A C) := by
  have h : Continuous (actualColumnChangePivot A C) :=
    continuous_iff_continuousAt.mpr fun L ↦ (actualColumnChangePivot_analytic A C L).continuousAt
  exact isOpen_ne_fun h.matrix_det continuous_const

theorem actualRowGraphChange_complexAnalytic (A C : Z) :
    AnalyticOnNhd ℂ (actualRowGraphChange A C) (actualRowGraphChangeDomain A C) := by
  intro K hK
  have hP := actualRowChangePivot_analytic A C K
  have hI := (matrix_inv_analytic (actualRowChangePivot A C K) hK).comp hP
  exact matrix_mul_analytic hI (actualRowChangeNumerator_analytic A C K)

theorem actualColumnGraphChange_complexAnalytic (A C : Z) :
    AnalyticOnNhd ℂ (actualColumnGraphChange A C) (actualColumnGraphChangeDomain A C) := by
  intro L hL
  have hP := actualColumnChangePivot_analytic A C L
  have hI := (matrix_inv_analytic (actualColumnChangePivot A C L) hL).comp hP
  exact matrix_mul_analytic (actualColumnChangeNumerator_analytic A C L) hI

theorem actualRowGraphChange_realAnalytic (A C : Z) :
    AnalyticOnNhd ℝ (actualRowGraphChange A C) (actualRowGraphChangeDomain A C) :=
  (actualRowGraphChange_complexAnalytic A C).restrictScalars

theorem actualColumnGraphChange_realAnalytic (A C : Z) :
    AnalyticOnNhd ℝ (actualColumnGraphChange A C) (actualColumnGraphChangeDomain A C) :=
  (actualColumnGraphChange_complexAnalytic A C).restrictScalars

#print axioms actualRowGraphChangeDomain_open
#print axioms actualColumnGraphChangeDomain_open
#print axioms actualRowGraphChange_complexAnalytic
#print axioms actualColumnGraphChange_complexAnalytic
#print axioms actualRowGraphChange_realAnalytic
#print axioms actualColumnGraphChange_realAnalytic
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeAnalytic

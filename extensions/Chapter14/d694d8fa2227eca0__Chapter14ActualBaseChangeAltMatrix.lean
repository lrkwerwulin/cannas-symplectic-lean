import CannasHarness.Chapter14ActualComplexAltCoefficientCodec
import CannasHarness.Chapter14ActualRealTangentPullback
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Matrices on the literal complexified alternating fibre

The real model basis is extended to the actual tensor complexification.
The entries of the scalar-extended map are the complex casts of the real
entries, and true alternating pullback evaluates by the full product of
these entries in each basis word. These entries are locally smooth
whenever the real continuous-linear map is locally smooth.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 780000
noncomputable section

open Set Module
open scoped TensorProduct ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*}

def cxBaseChangeMatrixEntry (b : Basis κ ℝ E) (D : E →L[ℝ] E) (i j : κ) : ℂ :=
  (b.coord i (D (b j)) : ℂ)

theorem cx_base_change_matrix_entry_actual (b : Basis κ ℝ E) (D : E →L[ℝ] E)
    (i j : κ) :
    (b.baseChange ℂ).coord i (D.toLinearMap.baseChange ℂ (b.baseChange ℂ j)) =
      cxBaseChangeMatrixEntry b D i j := by
  rw [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.coord_apply,
    Basis.baseChange_repr_tmul, cxBaseChangeMatrixEntry, Basis.coord_apply]
  simp [Algebra.smul_def]

def cxAltBaseChangeMatrix (b : Basis κ ℝ E) (D : E →L[ℝ] E)
    {k : ℕ} (u v : Fin k → κ) : ℂ :=
  ∏ i, cxBaseChangeMatrixEntry b D (v i) (u i)

theorem cx_alt_base_change_pull_eval [Fintype κ] (b : Basis κ ℝ E) (D : E →L[ℝ] E)
    {k : ℕ} (w : ActualAlt (Fin k) (Cx E)) (u : Fin k → κ) :
    cxActualAltCoeff (b.baseChange ℂ) (cxAltRealPull D.toLinearMap w) u =
      ∑ v : Fin k → κ, cxActualAltCoeff (b.baseChange ℂ) w v * cxAltBaseChangeMatrix b D u v := by
  let B := b.baseChange ℂ
  let z : Fin k → Cx E := fun i => D.toLinearMap.baseChange ℂ (B (u i))
  have h := DFunLike.congr_fun (cx_multilinear_coordinates B w.toMultilinearMap) z
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, cx_covector_product_apply,
    smul_eq_mul] at h
  change w z = ∑ v : Fin k → κ,
    cxActualAltCoeff B w v * cxAltBaseChangeMatrix b D u v
  calc
    w z = ∑ v : Fin k → κ, cxActualAltCoeff B w v * ∏ i, B.coord (v i) (z i) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact cx_base_change_matrix_entry_actual b D (v i) (u i)

end Matrix

section Smooth
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Type*} {s : Set X} {n : ℕ∞ω}

theorem cx_base_change_matrix_entry_smooth (b : Basis κ ℝ E) (D : X → E →L[ℝ] E)
    (hD : ContDiffOn ℝ n D s) (i j : κ) :
    ContDiffOn ℝ n (fun y => cxBaseChangeMatrixEntry b (D y) i j) s := by
  let A : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap
  have h := hD.clm_apply (contDiffOn_const (c := b j))
  exact A.contDiff.fun_comp_contDiffOn h

theorem cx_alt_base_change_matrix_entry_smooth (b : Basis κ ℝ E) (D : X → E →L[ℝ] E)
    (hD : ContDiffOn ℝ n D s) {k : ℕ} (u v : Fin k → κ) :
    ContDiffOn ℝ n (fun y => cxAltBaseChangeMatrix b (D y) u v) s :=
  contDiffOn_prod (t := Finset.univ)
    (fun i _ => cx_base_change_matrix_entry_smooth b D hD (v i) (u i))

theorem cx_alt_base_change_matrix_smooth [Fintype κ] (b : Basis κ ℝ E)
    (D : X → E →L[ℝ] E) (hD : ContDiffOn ℝ n D s) (k : ℕ) :
    ContDiffOn ℝ n (fun y (u v : Fin k → κ) => cxAltBaseChangeMatrix b (D y) u v) s :=
  contDiffOn_pi.mpr fun u =>
    contDiffOn_pi.mpr fun v => cx_alt_base_change_matrix_entry_smooth b D hD u v

end Smooth

#print axioms cxBaseChangeMatrixEntry
#print axioms cx_base_change_matrix_entry_actual
#print axioms cxAltBaseChangeMatrix
#print axioms cx_alt_base_change_pull_eval
#print axioms cx_base_change_matrix_entry_smooth
#print axioms cx_alt_base_change_matrix_entry_smooth
#print axioms cx_alt_base_change_matrix_smooth

end CannasHarness.Chapter14ActualComplexification

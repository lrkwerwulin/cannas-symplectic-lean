import CannasHarness.CodexAIGCUnnumbered15Wirtinger
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Analysis.InnerProductSpace.PiL2
import CannasHarness.CodexAIGCUnnumbered15WedgeBidegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Iterated insertion wedge coincides exactly with the coordinate determinant. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordered wedge of coordinate covectors, defined by the same insertion
wedge as §15.3's coefficient derivative. -/
def orderedWedge : (k : ℕ) → (Fin k → E →L[ℝ] ℂ) → E [⋀^Fin k]→L[ℝ] ℂ
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | k+1, L => covectorWedge (L 0) (orderedWedge k (L ∘ Fin.succ))

/-- With vector rows and covector columns, the determinant has precisely
the insertion-wedge normalization, without a factorial. -/
theorem orderedWedge_apply_det {k : ℕ} (L : Fin k → E →L[ℝ] ℂ) (v : Fin k → E) :
    orderedWedge k L v = (Matrix.of fun i j => L j (v i)).det := by
  induction k with
  | zero =>
    rw [Matrix.det_fin_zero]
    rfl
  | succ k ih =>
    rw [orderedWedge, covectorWedge_apply, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ih, ← Int.cast_smul_eq_zsmul ℂ]
    change ((↑((-1 : ℤ) ^ (i : ℕ))) : ℂ) *
        (L 0 (v i) * (Matrix.of fun a j => L (Fin.succ j) (v (i.succAbove a))).det) =
      (-1 : ℂ) ^ (i : ℕ) * L 0 (v i) *
        (Matrix.of fun a j => L (Fin.succ j) (v (i.succAbove a))).det
    push_cast
    ring

private theorem covectorMatrix_update {k : ℕ} (L : Fin k → E →L[ℝ] ℂ)
    (j : Fin k) (R : E →L[ℝ] ℂ) (v : Fin k → E) :
    (Matrix.of fun i t => (Function.update L j R t) (v i)) =
      (Matrix.of fun i t => L t (v i)).updateCol j (fun i => R (v i)) := by
  ext i t
  by_cases h : t = j
  · subst t
    simp
  · simp [Function.update_of_ne h, Matrix.updateCol_ne h]

/-- Coordinate replacement in one slot of the ordered wedge is additive. -/
theorem orderedWedge_map_update_add {k : ℕ} (L : Fin k → E →L[ℝ] ℂ)
    (j : Fin k) (R S : E →L[ℝ] ℂ) :
    orderedWedge k (Function.update L j (R + S)) =
      orderedWedge k (Function.update L j R) + orderedWedge k (Function.update L j S) := by
  ext v
  change orderedWedge k (Function.update L j (R + S)) v =
    orderedWedge k (Function.update L j R) v + orderedWedge k (Function.update L j S) v
  simp only [orderedWedge_apply_det, covectorMatrix_update]
  rw [show (fun i => (R + S) (v i)) = (fun i => R (v i)) + (fun i => S (v i)) from rfl,
    Matrix.det_updateCol_add]

/-- Coordinate replacement in one slot of the ordered wedge is ℂ-linear. -/
theorem orderedWedge_map_update_smul {k : ℕ} (L : Fin k → E →L[ℝ] ℂ)
    (j : Fin k) (c : ℂ) (R : E →L[ℝ] ℂ) :
    orderedWedge k (Function.update L j (c • R)) =
      c • orderedWedge k (Function.update L j R) := by
  ext v
  change orderedWedge k (Function.update L j (c • R)) v =
    c * orderedWedge k (Function.update L j R) v
  simp only [orderedWedge_apply_det, covectorMatrix_update]
  rw [show (fun i => (c • R) (v i)) = c • (fun i => R (v i)) from rfl,
    Matrix.det_updateCol_smul]

/-- Scalar extension of a real determinant computes the ordered wedge
of the corresponding complex-valued covectors. -/
theorem orderedWedge_ofReal_apply {k : ℕ} (L : Fin k → E →L[ℝ] ℝ) (v : Fin k → E) :
    orderedWedge k (fun j => Complex.ofRealCLM.comp (L j)) v =
      ((Matrix.of fun i j => L j (v i)).det : ℂ) := by
  rw [orderedWedge_apply_det]
  exact (Complex.ofRealHom.map_det (Matrix.of fun i j => L j (v i))).symm

#print axioms orderedWedge_ofReal_apply
#print axioms orderedWedge_map_update_add
#print axioms orderedWedge_map_update_smul
#print axioms orderedWedge_apply_det

end CannasHarness.Smooth.Ch15CoordinateExtDeriv


/-! §15.3, printed p.86 / PDF94:b009: exterior-coordinate expansion
in the real coordinate wedge basis, with complex-valued coefficients. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Manifold ContDiff
open Set Set.powersetCard Module

namespace CannasHarness.Smooth.Ch15RealBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Evaluation of a continuous alternating form on an increasing tuple
of real basis vectors. -/
def coefficient (b : Basis ι ℝ E) (A : E [⋀^Fin k]→L[ℝ] ℂ)
    (s : powersetCard ι k) : ℂ :=
  A (b ∘ ofFinEmbEquiv.symm s)

/-- A wedge of distinct real coordinate covectors, concretely given by
the determinant of their evaluations. -/
def realShape [FiniteDimensional ℝ E] (b : Basis ι ℝ E)
    (s : powersetCard ι k) : E [⋀^Fin k]→L[ℝ] ℝ := by
  let A := (exteriorPower.ιMultiDual ℝ k b s).compAlternatingMap (exteriorPower.ιMulti ℝ k)
  refine ⟨⟨A.toMultilinearMap, ?_⟩, A.map_eq_zero_of_eq⟩
  change Continuous fun v => (exteriorPower.ιMultiDual ℝ k b s) (exteriorPower.ιMulti ℝ k v)
  simp only [exteriorPower.ιMultiDual_apply_ιMulti]
  apply Continuous.matrix_det
  exact continuous_matrixOf.mpr (continuous_pi fun i => continuous_pi fun j =>
    (b.coord (ofFinEmbEquiv.symm s j)).continuous_of_finiteDimensional.comp (continuous_apply i))

/-- The same real wedge viewed as a complex-valued form. -/
def shape [FiniteDimensional ℝ E] (b : Basis ι ℝ E)
    (s : powersetCard ι k) : E [⋀^Fin k]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (realShape b s)

omit [Fintype ι] in
@[simp] theorem shape_apply [FiniteDimensional ℝ E] (b : Basis ι ℝ E)
    (s : powersetCard ι k) (v : Fin k → E) :
    shape b s v =
      ((Matrix.of fun i j => b.coord (ofFinEmbEquiv.symm s j) (v i)).det : ℂ) := by
  exact congrArg (fun x : ℝ => (x : ℂ)) (exteriorPower.ιMultiDual_apply_ιMulti ℝ k b s v)

/-- Exact expansion of a complex-valued real alternating form in
determinant wedges of a real coordinate basis. -/
theorem expansion [FiniteDimensional ℝ E] (b : Basis ι ℝ E)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) :
    A = ∑ s : powersetCard ι k, coefficient b A s • shape b s := by
  ext v
  let L := exteriorPower.alternatingMapLinearEquiv A.toAlternatingMap
  have h := congrArg L ((b.exteriorPower k).sum_repr (exteriorPower.ιMulti ℝ k v))
  change L (∑ s : powersetCard ι k,
      (b.exteriorPower k).repr (exteriorPower.ιMulti ℝ k v) s • b.exteriorPower k s) =
    L (exteriorPower.ιMulti ℝ k v) at h
  rw [map_sum] at h
  have hL (s : powersetCard ι k) : L (b.exteriorPower k s) = coefficient b A s := by
    simp [L, exteriorPower.basis_apply, exteriorPower.ιMulti_family, coefficient]
  rw [ContinuousAlternatingMap.sum_apply]
  rw [show A v = L (exteriorPower.ιMulti ℝ k v) from
      (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti A.toAlternatingMap v).symm,
    ← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, hL, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, ContinuousAlternatingMap.smul_apply, shape_apply]
  rw [Complex.real_smul, smul_eq_mul]
  exact mul_comm _ _

/-- Evaluation on a fixed tuple is continuous and real linear in the form. -/
def evaluate (v : Fin k → E) : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  (show (E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ℂ from
     { toFun := fun A => A v
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }).mkContinuous (∏ j, ‖v j‖)
    (fun A => (A.le_opNorm v).trans_eq (mul_comm _ _))

omit [Fintype ι] in
/-- Coefficients of a smooth chart-valued form are genuinely smooth,
because each is evaluation on a fixed tuple. -/
theorem contDiffOn_coefficient {t : Set E}
    {F : E → E [⋀^Fin k]→L[ℝ] ℂ} (hF : ContDiffOn ℝ ∞ F t)
    (b : Basis ι ℝ E) (s : powersetCard ι k) :
    ContDiffOn ℝ ∞ (fun y => coefficient b (F y) s) t :=
  (evaluate (b ∘ ofFinEmbEquiv.symm s)).contDiff.comp_contDiffOn hF

/-- Real coordinates of the actual complex chart, ordered with all real
coordinates before all imaginary coordinates, and each block increasing. -/
def chartRealBasis (n : ℕ) : Basis (Fin (2*n)) ℝ (Ch15Chart n) :=
  (Complex.basisOneI.smulTower (EuclideanSpace.basisFun (Fin n) ℂ).toBasis).reindex
    finProdFinEquiv

/-- The same dx, dy of V32, indexed in the real basis order. -/
def chartRealCovector {n : ℕ} (a : Fin (2*n)) : Ch15Chart n →L[ℝ] ℂ :=
  let ij := finProdFinEquiv.symm a
  if ij.1 = (0 : Fin 2) then Ch15Wirtinger.dx ij.2 else Ch15Wirtinger.dy ij.2

theorem chartRealBasis_coord {n : ℕ} (a : Fin (2*n)) (v : Ch15Chart n) :
    ((chartRealBasis n).coord a v : ℂ) = chartRealCovector a v := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2*n)).surjective a
  unfold chartRealCovector chartRealBasis
  rw [Basis.coord_apply, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Basis.smulTower_repr]
  change (Complex.basisOneI.repr (v j) i : ℂ) =
    (if i = 0 then Ch15Wirtinger.dx j else Ch15Wirtinger.dy j) v
  rw [show Complex.basisOneI.repr (v j) i = ![(v j).re, (v j).im] i from
    congrFun (Complex.coe_basisOneI_repr (v j)) i]
  fin_cases i <;> simp [Ch15Wirtinger.dx_apply, Ch15Wirtinger.dy_apply]

/-- Each basis shape is exactly the unit-normalized determinant of the
ordered dx, dy coordinate covectors, with no factorial. -/
theorem chart_shape_apply {n : ℕ} (s : powersetCard (Fin (2*n)) k)
    (v : Fin k → Ch15Chart n) :
    shape (chartRealBasis n) s v =
      (Matrix.of fun i j => chartRealCovector (ofFinEmbEquiv.symm s j) (v i)).det := by
  rw [shape_apply]
  change Complex.ofRealHom (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact chartRealBasis_coord _ _

/-- The exact local coefficient expansion of a smooth complex-valued form
on the actual chart target, with explicitly smooth coefficients. -/
theorem atlas_realCoordinateExpansion {M : Type*} {n : ℕ} [TopologicalSpace M]
    [ChartedSpace (Ch15Chart n) M] [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M) :
    let B := chartRealBasis n
    let t := (chartAt (Ch15Chart n) x).target
    let a := fun s y => coefficient B (ComplexForm.inChart β x y) s
    (∀ s, ContDiffOn ℝ ∞ (a s) t) ∧
      EqOn (ComplexForm.inChart β x) (fun y => ∑ s, a s y • shape B s) t := by
  dsimp only
  exact ⟨fun s => contDiffOn_coefficient (hβ x) (chartRealBasis n) s,
    fun y _ => expansion (chartRealBasis n) (ComplexForm.inChart β x y)⟩

#print axioms shape_apply
#print axioms expansion
#print axioms contDiffOn_coefficient
#print axioms chartRealBasis_coord
#print axioms chart_shape_apply
#print axioms atlas_realCoordinateExpansion

end CannasHarness.Smooth.Ch15RealBasis

namespace CannasHarness.Smooth.Ch15RealBasis

open scoped BigOperators Manifold ContDiff
open Set Set.powersetCard
open Ch15CoordinateExtDeriv

/-- The real chart shape is the same recursively normalized wedge as in
the earlier exterior derivative and bidegree formulas. -/
theorem chart_shape_eq_orderedWedge {n k : ℕ} (s : powersetCard (Fin (2*n)) k) :
    shape (chartRealBasis n) s =
      orderedWedge k (fun j => chartRealCovector (ofFinEmbEquiv.symm s j)) := by
  ext v
  rw [chart_shape_apply, orderedWedge_apply_det]

/-- §15.3 p94:b009: local smooth real coordinate wedge expansion of the
actual complex-valued manifold form, with its explicit coefficients. -/
theorem atlas_orderedRealWedgeExpansion {M : Type*} {n k : ℕ} [TopologicalSpace M]
    [ChartedSpace (Ch15Chart n) M] [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M) :
    let B := chartRealBasis n
    let t := (chartAt (Ch15Chart n) x).target
    let a := fun s y => coefficient B (ComplexForm.inChart β x y) s
    (∀ s, ContDiffOn ℝ ∞ (a s) t) ∧
      EqOn (ComplexForm.inChart β x)
        (fun y => ∑ s : powersetCard (Fin (2*n)) k,
          a s y • orderedWedge k (fun j => chartRealCovector (ofFinEmbEquiv.symm s j))) t := by
  simpa only [← chart_shape_eq_orderedWedge] using atlas_realCoordinateExpansion β hβ x

#print axioms chart_shape_eq_orderedWedge
#print axioms atlas_orderedRealWedgeExpansion

end CannasHarness.Smooth.Ch15RealBasis

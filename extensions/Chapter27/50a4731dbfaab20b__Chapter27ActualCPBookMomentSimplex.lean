import CannasHarness.Chapter27ActualCPBookPhaseSubtorus
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt

/-! Every point of the proposed simplex is realized by a true nonzero
homogeneous point with norm one. This proves the full image of the
actual moment map, rather than a list of fixed point values. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators Manifold
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch26HW20Hopf Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP
variable (n : ℕ)
local notation "N" => Fin (n+1)
local notation "V" => Fin n → ℝ
local notation "E" => EuclideanSpace ℂ N

def cpBookMomentSimplex : Set V :=
  {x | (∀ j : Fin n, x j ≤ 0) ∧ -(1/2 : ℝ) ≤ ∑ j : Fin n, x j}

theorem cpBookMomentSum_formula (z : E) (hz : z ≠ 0) :
    (∑ j : Fin n, cpBookMomentCoordinates n (hw20CPProjection n z) j) =
      -(1/2 : ℝ) * (∑ j : Fin n, Complex.normSq (z j.succ)) / bookSquareNorm z := by
  simp only [cpBookMomentCoordinates_formula n z hz, ← Finset.sum_div, ← Finset.mul_sum]

theorem cpBookMomentCoordinates_mem (p : HW20NativeCP n) :
    cpBookMomentCoordinates n p ∈ cpBookMomentSimplex n := by
  obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
  have hZ : 0 < bookSquareNorm z := pow_pos (norm_pos_iff.mpr hz) _
  refine ⟨?_,?_⟩
  · intro j
    rw [cpBookMomentCoordinates_formula n z hz j]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Complex.normSq_nonneg _)) hZ.le
  · change -(1/2 : ℝ) ≤ ∑ j : Fin n, cpBookMomentCoordinates n (hw20CPProjection n z) j
    rw [cpBookMomentSum_formula n z hz, le_div_iff₀ hZ,
      bookSquareNorm_eq_coordinate_normSq,Fin.sum_univ_succ]
    linarith [Complex.normSq_nonneg (z 0)]

/-- The genuine barycentric weights obtained from the negative radian
normalization. The unused first homogeneous coordinate has the residual weight. -/
def cpBookMomentWeights (x : V) : N → ℝ :=
  Fin.cons (α := fun _ : N => ℝ) (1 + 2 * ∑ j : Fin n, x j) (fun j => -2 * x j)

theorem cpBookMomentWeights_nonneg (x : V) (hx : x ∈ cpBookMomentSimplex n) (i : N) :
    0 ≤ cpBookMomentWeights n x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cpBookMomentWeights,Fin.cons_zero]
    linarith [hx.2]
  · rw [cpBookMomentWeights,Fin.cons_succ]
    linarith [hx.1 j]

theorem cpBookMomentWeights_sum (x : V) :
    (∑ j : N, cpBookMomentWeights n x j) = 1 := by
  simp only [cpBookMomentWeights,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    ← Finset.mul_sum]
  ring

def cpBookMomentRealization (x : V) : E :=
  WithLp.toLp 2 (fun j => (Real.sqrt (cpBookMomentWeights n x j) : ℂ))

theorem cpBookMomentRealization_normSq_coordinate (x : V) (hx : x ∈ cpBookMomentSimplex n) (j : N) :
    Complex.normSq (cpBookMomentRealization n x j) = cpBookMomentWeights n x j := by
  change Complex.normSq (Real.sqrt (cpBookMomentWeights n x j) : ℂ) = _
  rw [Complex.normSq_ofReal,Real.mul_self_sqrt (cpBookMomentWeights_nonneg n x hx j)]

theorem cpBookMomentRealization_normSq (x : V) (hx : x ∈ cpBookMomentSimplex n) :
    bookSquareNorm (cpBookMomentRealization n x) = 1 := by
  rw [bookSquareNorm_eq_coordinate_normSq]
  simp only [cpBookMomentRealization_normSq_coordinate n x hx, cpBookMomentWeights_sum]

theorem cpBookMomentRealization_nonzero (x : V) (hx : x ∈ cpBookMomentSimplex n) :
    cpBookMomentRealization n x ≠ 0 := by
  have h := cpBookMomentRealization_normSq n x hx
  intro h0
  rw [h0] at h
  norm_num [bookSquareNorm] at h

theorem cpBookMomentRealization_exact (x : V) (hx : x ∈ cpBookMomentSimplex n) :
    cpBookMomentCoordinates n (hw20CPProjection n (cpBookMomentRealization n x)) = x := by
  funext j
  rw [cpBookMomentCoordinates_formula n _ (cpBookMomentRealization_nonzero n x hx) j,
    cpBookMomentRealization_normSq n x hx, cpBookMomentRealization_normSq_coordinate n x hx,
    cpBookMomentWeights,Fin.cons_succ,div_one]
  ring

/-- Exact moment image using every original nonzero projective ray. -/
theorem cpBookMomentImage : range (cpBookMomentCoordinates n) = cpBookMomentSimplex n := by
  apply Subset.antisymm
  · rintro x ⟨p,rfl⟩
    exact cpBookMomentCoordinates_mem n p
  · intro x hx
    exact ⟨hw20CPProjection n (cpBookMomentRealization n x),
      cpBookMomentRealization_exact n x hx⟩

/-- The actual origin and negative half coordinate vectors. -/
def cpBookSimplexVertex : N → V :=
  Fin.cons (α := fun _ : N => V) 0 (fun j => Pi.single j (-(1/2 : ℝ)))

theorem cpBookSimplex_convex : Convex ℝ (cpBookMomentSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro j
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.1 j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy.1 j))
  · change -(1/2 : ℝ) ≤ ∑ j : Fin n, (a * x j + b * y j)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith [mul_nonneg ha (sub_nonneg.mpr hx.2),
      mul_nonneg hb (sub_nonneg.mpr hy.2)]

theorem cpBookSimplex_vertex_mem (i : N) : cpBookSimplexVertex n i ∈ cpBookMomentSimplex n := by
  classical
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cpBookSimplexVertex, cpBookMomentSimplex]
  · rw [cpBookSimplexVertex,Fin.cons_succ]
    refine ⟨?_,?_⟩
    · intro k
      simp only [Pi.single_apply]
      split <;> norm_num
    · change -(1/2 : ℝ) ≤ ∑ k : Fin n, Pi.single j (-(1/2 : ℝ)) k
      simp [Pi.single_apply]

theorem cpBookMomentWeights_barycentric (x : V) :
    (∑ j : N, cpBookMomentWeights n x j • cpBookSimplexVertex n j) = x := by
  classical
  funext i
  rw [Finset.sum_apply,Fin.sum_univ_succ]
  simp only [cpBookMomentWeights,cpBookSimplexVertex,Fin.cons_zero,Fin.cons_succ,
    Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero,zero_add,Pi.single_apply,mul_ite]
  simp
  ring

theorem cpBookMomentImage_convexHull :
    range (cpBookMomentCoordinates n) = convexHull ℝ (range (cpBookSimplexVertex n)) := by
  rw [cpBookMomentImage]
  apply Subset.antisymm
  · intro x hx
    have h := (convex_convexHull ℝ (range (cpBookSimplexVertex n))).sum_mem
      (t := Finset.univ) (w := cpBookMomentWeights n x)
      (fun i _ => cpBookMomentWeights_nonneg n x hx i) (cpBookMomentWeights_sum n x)
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    rwa [cpBookMomentWeights_barycentric n x] at h
  · apply convexHull_min
    · rintro x ⟨i,rfl⟩
      exact cpBookSimplex_vertex_mem n i
    · exact cpBookSimplex_convex n

/-- Original §27.3's CP³ exercise, with the same native Hamiltonian
action and its negative-half tetrahedron in book radian coordinates. -/
theorem originalCP3MomentPolytope :
    (cpBookPhaseAction 3).IsHamiltonian (hw20OriginalFubiniStudy 3) ∧
    IsMomentMap (cpBookPhaseAction 3) (hw20OriginalFubiniStudy 3) (cpBookPhaseMoment 3) ∧
    range (cpBookMomentCoordinates 3) = convexHull ℝ
      (insert 0 (range (fun j : Fin 3 => Pi.single j (-(1/2 : ℝ))))) := by
  refine ⟨cpBookPhaseAction_isHamiltonian 3,cpBookPhaseMoment_isMomentMap 3,?_⟩
  rw [cpBookMomentImage_convexHull 3]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mem_insert (0 : Fin 3 → ℝ) _
    · exact mem_insert_of_mem _ (mem_range_self j)
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,Fin.cons_succ _ _ j⟩

#print axioms cpBookMomentCoordinates_mem
#print axioms cpBookMomentRealization_exact
#print axioms cpBookMomentImage
#print axioms cpBookMomentImage_convexHull
#print axioms originalCP3MomentPolytope
end CannasHarness.Smooth.Ch27CPBookPolytope

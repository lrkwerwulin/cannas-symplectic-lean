import CannasHarness.Chapter27ActualHW21PositiveSylvester
import CannasHarness.Chapter28ActualRealDiagonalInverseRoot

/-!
# Canonical positive square root on the actual positive-spectrum locus

The root is independent of the choice of eigenbasis or metric. It is
produced by the positive real square root of each actual eigenvalue.
A nonsymmetric root near a positive one can later be recognized without
a moving adjoint: if it is positive for the fixed center metric, there
are no negative root eigenvectors in any true positive eigenspace.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

noncomputable section
open Function Module

namespace CannasHarness.Smooth.Ch27HW21PositivePolar
open CannasHarness.Chapter28ActualPositiveMetricEigenbasis
open CannasHarness.Chapter28ActualRealDiagonalInverseRoot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The positive scalar roots on the original eigenbasis give a
positive-spectrum root on the unchanged native operator space. -/
theorem hw21PositiveSquareRoot_exists (B : End E) (hB : hw21PositiveSpectrum B) :
    ∃ S : End E, hw21Square S = B ∧ hw21PositiveSpectrum S := by
  obtain ⟨ι,b,r,hr,hb⟩ := hB
  let S : End E := (actualRealDiagonalOperator b r Real.sqrt).toContinuousLinearMap
  have hS (i : ι) : S (b i) = Real.sqrt (r i) • b i :=
    actualRealDiagonalOperator_basis b r Real.sqrt i
  refine ⟨S, ?_, ι, b, Real.sqrt ∘ r, fun i => Real.sqrt_pos.2 (hr i), hS⟩
  suffices he : (hw21Square S).toLinearMap = B.toLinearMap by
    exact ContinuousLinearMap.coe_injective he
  apply b.ext
  intro i
  change S (S (b i)) = B (b i)
  rw [hS, map_smul, hS, hb, smul_smul, Real.mul_self_sqrt (hr i).le]

/-- Canonical root: any choice from the nonempty locus agrees by the
mixed Sylvester theorem. Nothing is asserted off this locus. -/
def hw21PositiveRoot (B : End E) : End E := by
  classical
  exact if h : hw21PositiveSpectrum B then Classical.choose (hw21PositiveSquareRoot_exists B h)
    else 0

theorem hw21PositiveRoot_spec (B : End E) (hB : hw21PositiveSpectrum B) :
    hw21Square (hw21PositiveRoot B) = B ∧ hw21PositiveSpectrum (hw21PositiveRoot B) := by
  classical
  unfold hw21PositiveRoot
  rw [dif_pos hB]
  exact Classical.choose_spec (hw21PositiveSquareRoot_exists B hB)

theorem hw21PositiveRoot_eq_of_square {B S : End E} (hB : hw21PositiveSpectrum B)
    (hS : hw21PositiveSpectrum S) (hSq : hw21Square S = B) : hw21PositiveRoot B = S := by
  have h := hw21PositiveRoot_spec B hB
  exact hw21Square_inj_of_positiveSpectrum h.2 hS (h.1.trans hSq.symm)

/-- Actual positivity for a metric which makes the original operator
positive self-adjoint. Factoring the diagonal root once more proves
strict positivity even when the chosen eigenbasis is not orthonormal. -/
theorem hw21PositiveRoot_metric (g : LinearMap.BilinForm ℝ E) (B : End E)
    (hSym : ∀ x y, g x y = g y x) (hPos : ∀ x, x ≠ 0 → 0 < g x x)
    (hAdj : ∀ x y, g (B x) y = g x (B y)) (hPosB : ∀ x, x ≠ 0 → 0 < g (B x) x) :
    (∀ x y, g (hw21PositiveRoot B x) y = g x (hw21PositiveRoot B y)) ∧
      ∀ x, x ≠ 0 → 0 < g (hw21PositiveRoot B x) x := by
  obtain ⟨ι,b,_,r,hr,hb⟩ := exists_actualPositiveMetric_eigenbasis g B.toLinearMap hSym hPos hAdj hPosB
  let S : End E := (actualRealDiagonalOperator b r Real.sqrt).toContinuousLinearMap
  let f : ℝ → ℝ := Real.sqrt ∘ Real.sqrt
  let Q : E →ₗ[ℝ] E := actualRealDiagonalOperator b r f
  have hS (i : ι) : S (b i) = Real.sqrt (r i) • b i :=
    actualRealDiagonalOperator_basis b r Real.sqrt i
  have hBS : hw21Square S = B := by
    suffices he : (hw21Square S).toLinearMap = B.toLinearMap by
      exact ContinuousLinearMap.coe_injective he
    apply b.ext
    intro i
    change S (S (b i)) = B (b i)
    rw [hS, map_smul, hS, (show B (b i) = r i • b i from hb i), smul_smul, Real.mul_self_sqrt (hr i).le]
  have hRB : hw21PositiveRoot B = S := hw21PositiveRoot_eq_of_square
    ⟨ι,b,r,hr,hb⟩ ⟨ι,b,Real.sqrt ∘ r,fun i => Real.sqrt_pos.2 (hr i),hS⟩ hBS
  have hSq : Q.comp Q = S.toLinearMap := by
    apply b.ext
    intro i
    change Q (Q (b i)) = S (b i)
    rw [actualRealDiagonalOperator_basis, map_smul, actualRealDiagonalOperator_basis, hS, smul_smul]
    change (Real.sqrt (Real.sqrt (r i)) * Real.sqrt (Real.sqrt (r i))) • b i = _
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hQI := actualRealDiagonalOperator_injective b r f
    (fun i => (Real.sqrt_pos.2 (Real.sqrt_pos.2 (hr i))).ne')
  rw [hRB]
  refine ⟨actualRealDiagonalOperator_selfAdjoint g b r B.toLinearMap hb hAdj Real.sqrt, ?_⟩
  intro x hx
  have hxQ : Q x ≠ 0 := fun h => hx (hQI (h.trans Q.map_zero.symm))
  have hQQ : Q (Q x) = S x := DFunLike.congr_fun hSq x
  rw [← hQQ, actualRealDiagonalOperator_selfAdjoint g b r B.toLinearMap hb hAdj f]
  exact hPos _ hxQ

/-- Any actual root positive for one fixed bilinear metric agrees with
the canonical root of its square if that square has positive spectrum.
The competing root is not assumed self-adjoint or diagonalizable. -/
theorem hw21PositiveRoot_eq_of_fixedMetric {B S : End E} (hB : hw21PositiveSpectrum B)
    (hSq : hw21Square S = B) (g : LinearMap.BilinForm ℝ E)
    (hg : ∀ x, x ≠ 0 → 0 < g x x) (hS : ∀ x, x ≠ 0 → 0 < g (S x) x) :
    hw21PositiveRoot B = S := by
  obtain ⟨ι,b,r,hr,hb⟩ := hB
  have hEig (i : ι) : S (b i) = Real.sqrt (r i) • b i := by
    let c := Real.sqrt (r i)
    let x := b i
    let y := S x - c • x
    have hc : 0 < c := Real.sqrt_pos.2 (hr i)
    have hcc : c * c = r i := Real.mul_self_sqrt (hr i).le
    have hSS : S (S x) = r i • x :=
      (congrArg (fun F : End E => F x) hSq).trans (hb i)
    have hy : S y = (-c) • y := by
      calc
        S y = r i • x - c • S x := by
          change S (S x - c • x) = _
          rw [map_sub, map_smul, hSS]
        _ = (-c) • y := by
          change _ = (-c) • (S x - c • x)
          rw [smul_sub, smul_smul, neg_mul, hcc, neg_smul, neg_smul]
          abel
    have hz : y = 0 := by
      by_contra hn
      have hp := hS y hn
      rw [hy, map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
      exact (not_lt_of_ge (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (hg y hn)).le hp)
    exact sub_eq_zero.mp hz
  exact hw21PositiveRoot_eq_of_square ⟨ι,b,r,hr,hb⟩
    ⟨ι,b,Real.sqrt ∘ r,fun i => Real.sqrt_pos.2 (hr i),hEig⟩ hSq

/-- A genuine intertwiner of the actual input operators intertwines
their canonical roots. No isometry or common metric is required. -/
theorem hw21PositiveRoot_intertwines {B C : End E}
    (hB : hw21PositiveSpectrum B) (hC : hw21PositiveSpectrum C) (R : End E)
    (hR : B * R = R * C) : hw21PositiveRoot B * R = R * hw21PositiveRoot C := by
  let S := hw21PositiveRoot B
  let T := hw21PositiveRoot C
  obtain ⟨hSqS,hS⟩ := hw21PositiveRoot_spec B hB
  obtain ⟨hSqT,hT⟩ := hw21PositiveRoot_spec C hC
  change S * S = B at hSqS
  change T * T = C at hSqT
  have hz : hw21Sylvester S T (S * R - R * T) = hw21Sylvester S T 0 := by
    rw [map_zero, hw21Sylvester_apply, mul_sub, sub_mul, ← mul_assoc S S R,
      ← mul_assoc S R T, mul_assoc R T T, hSqS, hSqT, hR]
    abel
  exact sub_eq_zero.mp (hw21Sylvester_injective S T hS hT hz)

#print axioms hw21PositiveSquareRoot_exists
#print axioms hw21PositiveRoot_spec
#print axioms hw21PositiveRoot_eq_of_square
#print axioms hw21PositiveRoot_metric
#print axioms hw21PositiveRoot_eq_of_fixedMetric
#print axioms hw21PositiveRoot_intertwines
end CannasHarness.Smooth.Ch27HW21PositivePolar

import CannasHarness.CodexAIGCVolume
import CannasHarness.CodexAIGCUnnumbered30TransitionJacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Exact real-model normalization for Cannas's Liouville density

The retained complex coordinates and textbook Euclidean coordinates have
exactly the same Lebesgue normalization under their real coordinate map.
In the textbook basis the transported standard symplectic tensor has
determinant one. This file does not transport the quotient atlas.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Matrix Set MeasureTheory CannasHarness.Smooth
open scoped BigOperators ContDiff Manifold

variable {n : ℕ}

/-- Block ordering: imaginary positions first, real positions second.
All determinant and volume conclusions are independent of this reindexing. -/
def ch30ImagRealIndex (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

/-- The exact textbook Euclidean space, with its ordinary norm and volume,
as a continuous linear re-expression of the retained complex coordinates. -/
def ch30RealCoordinateEquiv (n : ℕ) :
    (Fin n → ℂ) ≃L[ℝ] RealCoordinates (2 * n) :=
  ((ch30ImagRealCoordinates n).trans
    ((LinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * n) ↦ ℝ) (ch30ImagRealIndex n)).trans
      (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm)).toContinuousLinearEquiv

theorem ch30ImagRealCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (ch30ImagRealCoordinates n) := by
  let e := (ch30ImagRealCoordinates n).toContinuousLinearEquiv
  have he : Measurable (ch30ImagRealCoordinates n) := e.continuous.measurable
  refine ⟨he,?_⟩
  rw [volume_pi (ι := Fin n ⊕ Fin n)]
  apply (Measure.pi_eq (μ := fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) ?_).symm
  intro s hs
  rw [Measure.map_apply he (MeasurableSet.pi Set.countable_univ (fun i _ ↦ hs i))]
  let R (i : Fin n) := Complex.measurableEquivRealProd ⁻¹'
    (s (.inr i) ×ˢ s (.inl i))
  have hpre : (ch30ImagRealCoordinates n) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ R := by
    ext x
    simp only [mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      exact ⟨h (.inr i), h (.inl i)⟩
    · intro h i
      cases i with
      | inl i => exact (h i).2
      | inr i => exact (h i).1
  rw [hpre, volume_pi, Measure.pi_pi]
  have hR (i : Fin n) : volume (R i) = volume (s (.inr i)) * volume (s (.inl i)) := by
    exact (Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((hs (.inr i)).prod (hs (.inl i))).nullMeasurableSet).trans (Measure.prod_prod _ _)
  simp only [hR, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rw [mul_comm]

/-- Exact preservation of Lebesgue normalization in the textbook model. -/
theorem ch30RealCoordinateEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (ch30RealCoordinateEquiv n) := by
  exact (PiLp.volume_preserving_toLp (Fin (2 * n))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * n) ↦ ℝ)
      (ch30ImagRealIndex n)).comp (ch30ImagRealCoordinates_measurePreserving n))

/-- The literal retained standard tensor written on the textbook Euclidean model. -/
def ch30RealStandardTensor (n : ℕ) : RealCoordinates (2 * n) [⋀^Fin 2]→L[ℝ] ℝ :=
  (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
    (ch30RealCoordinateEquiv n).symm.toContinuousLinearMap

private theorem ch30RealCoordinateEquiv_symm_single (i : Fin (2 * n)) :
    (ch30RealCoordinateEquiv n).symm (EuclideanSpace.single i 1) =
      ch30ImagRealBasis n ((ch30ImagRealIndex n).symm i) := by
  apply (ch30ImagRealCoordinates n).injective
  funext j
  simp [ch30RealCoordinateEquiv, ch30ImagRealBasis, EuclideanSpace.ofLp_single,
    LinearEquiv.piCongrLeft, Pi.single_apply, ← (ch30ImagRealIndex n).apply_eq_iff_eq]

private theorem ch30RealStandardTensor_single_eq_J (i j : Fin (2 * n)) :
    ch30RealStandardTensor n ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      Matrix.J (Fin n) ℝ ((ch30ImagRealIndex n).symm i) ((ch30ImagRealIndex n).symm j) := by
  let B := ch30ImagRealBasis n
  let e := ch30RealCoordinateEquiv n
  have htuple : (fun k ↦ e.symm (![EuclideanSpace.single i 1, EuclideanSpace.single j 1] k)) =
      ![B ((ch30ImagRealIndex n).symm i), B ((ch30ImagRealIndex n).symm j)] := by
    funext k
    fin_cases k <;> exact ch30RealCoordinateEquiv_symm_single _
  change delzantCoordinateStdForm (Fin n) (fun k ↦ e.symm
    (![EuclideanSpace.single i 1, EuclideanSpace.single j 1] k)) = _
  rw [htuple]
  let a := (ch30ImagRealIndex n).symm i
  let b := (ch30ImagRealIndex n).symm j
  change delzantCoordinateStdForm (Fin n) ![B a,B b] = Matrix.J (Fin n) ℝ a b
  have hrepr (u : Fin n ⊕ Fin n) (k : Fin n) :
      ((B u k).im = (Pi.single u (1 : ℝ) : (Fin n ⊕ Fin n → ℝ)) (.inl k)) ∧
      ((B u k).re = (Pi.single u (1 : ℝ) : (Fin n ⊕ Fin n → ℝ)) (.inr k)) := by
    have he : B u = (ch30ImagRealCoordinates n).symm
        (Pi.single u (1 : ℝ) : (Fin n ⊕ Fin n → ℝ)) := by
      simp [B, ch30ImagRealBasis, Pi.basisFun_apply]
    rw [he]
    exact ⟨rfl,rfl⟩
  rw [delzantCoordinateStdForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (hrepr a _).1,
    (hrepr a _).2, (hrepr b _).1, (hrepr b _).2]
  cases a <;> cases b <;>
    simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply, mul_ite, ite_mul,
      ← Finset.sum_sub_distrib, eq_comm]

/-- The literal textbook basis matrix of the transported tensor. -/
def ch30RealStandardTensorMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j ↦ ch30RealStandardTensor n ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The determinant used by the book's Liouville density is exactly one for
the standard tensor in the standard textbook single-coordinate basis. -/
theorem ch30RealStandardTensor_basis_det :
    (ch30RealStandardTensorMatrix n).det = 1 := by
  have hM : ch30RealStandardTensorMatrix n =
      Matrix.reindex (ch30ImagRealIndex n) (ch30ImagRealIndex n) (Matrix.J (Fin n) ℝ) := by
    funext i j
    exact ch30RealStandardTensor_single_eq_J i j
  rw [hM, Matrix.det_reindex_self]
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 (-1) 0 1
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 0 1 1
  have hfact : Matrix.J (Fin n) ℝ = U * L * U := by
    simp [U, L, Matrix.J, Matrix.fromBlocks_multiply]
  have hu : U.det = 1 := by simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hl : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  rw [hfact, Matrix.det_mul, Matrix.det_mul, hu, hl, one_mul, one_mul]

/-- Literal original textbook density, once a real-model chart has the
transported standard coefficient. This does not construct such an atlas. -/
theorem ch30_liouvilleDensity_eq_one_of_standard_chart {X : Type*}
    [TopologicalSpace X] [ChartedSpace (RealCoordinates (2 * n)) X]
    [IsManifold 𝓘(ℝ, RealCoordinates (2 * n)) ∞ X]
    (s : SymplecticForm (RealCoordinates (2 * n)) X) (p : X) (y : RealCoordinates (2 * n))
    (h : Form.inChart s.form p y = ch30RealStandardTensor n) :
    liouvilleDensity s p y = 1 := by
  unfold liouvilleDensity
  rw [h]
  change Real.sqrt (ch30RealStandardTensorMatrix n).det = 1
  rw [ch30RealStandardTensor_basis_det, Real.sqrt_one]

/-- In a chart with the transported standard coefficient, the exact
right-hand side of the original Liouville local-density axiom reduces to
ordinary Euclidean volume. -/
theorem ch30_liouvilleDensity_lintegral_eq_volume_of_standard_chart {X : Type*}
    [TopologicalSpace X] [ChartedSpace (RealCoordinates (2 * n)) X]
    [IsManifold 𝓘(ℝ, RealCoordinates (2 * n)) ∞ X]
    (s : SymplecticForm (RealCoordinates (2 * n)) X) (p : X)
    (U : Set (RealCoordinates (2 * n))) (hU : MeasurableSet U)
    (h : ∀ y ∈ U, Form.inChart s.form p y = ch30RealStandardTensor n) :
    (∫⁻ y in U, ENNReal.ofReal (liouvilleDensity s p y) ∂volume) = volume U := by
  have he : (fun y ↦ ENNReal.ofReal (liouvilleDensity s p y)) =ᵐ[(volume :
      Measure (RealCoordinates (2 * n))).restrict U] (fun _ ↦ (1 : ENNReal)) := by
    filter_upwards [ae_restrict_mem hU] with y hy
    rw [ch30_liouvilleDensity_eq_one_of_standard_chart s p y (h y hy), ENNReal.ofReal_one]
  rw [lintegral_congr_ae he, lintegral_one, Measure.restrict_apply_univ]

#print axioms ch30ImagRealCoordinates_measurePreserving
#print axioms ch30RealCoordinateEquiv_measurePreserving
#print axioms ch30RealStandardTensor_basis_det
#print axioms ch30_liouvilleDensity_eq_one_of_standard_chart
#print axioms ch30_liouvilleDensity_lintegral_eq_volume_of_standard_chart

end CannasHarness.Delzant

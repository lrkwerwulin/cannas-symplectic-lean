import CannasHarness.BookPolarMetricUniqueness
import CannasHarness.BookPolarPairingOperator
import CannasHarness.BookCayleyFamily

/-! # Pairing-only equivariance of the native polar construction
The linear ingredient of the first Remark to Cannas §13.1, print p.74 /
PDF82 b007. Uses the verified positive roots and polar uniqueness, with no
closed exterior form or smoothly chosen basis. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Smooth.BookAlmostSymplecticLinear

open BookCompatibleFiberCayley BookCayleyFamily BookPolarPairingOperator
  BookPolarSquareIFT BookPolarRootSmooth BookPolarFixedMetric BookPolarVariableMetric BookPolarMetricUniqueness

variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Represent the actual pullback pairing by the fixed Hilbert-model
inner product, for any chosen continuous linear coordinate equivalence. -/
def pairingInModel (S : F ≃L[ℝ] V) (b : LinearMap.BilinForm ℝ V) : Op F :=
  operatorOfBilinear (b.compl₁₂ S.toLinearEquiv.toLinearMap S.toLinearEquiv.toLinearMap)

theorem pairingInModel_apply (S : F ≃L[ℝ] V) (b : LinearMap.BilinForm ℝ V)
    (u v : F) : inner ℝ (pairingInModel S b u) v = b (S u) (S v) :=
  operatorOfBilinear_pair _ u v

theorem pairingInModel_positive (S : F ≃L[ℝ] V) (b : LinearMap.BilinForm ℝ V)
    (hS : ∀ u v, b u v = b v u) (hP : ∀ u, u ≠ 0 → 0 < b u u) :
    SymmetricPositive (pairingInModel S b) := by
  constructor
  · intro u v
    rw [real_inner_comm (pairingInModel S b v) u, pairingInModel_apply, pairingInModel_apply]
    exact hS _ _
  · intro u hu
    rw [pairingInModel_apply]
    exact hP _ (fun hh => hu (S.injective (hh.trans S.map_zero.symm)))

theorem pairingInModel_alternating (S : F ≃L[ℝ] V) (b : LinearMap.BilinForm ℝ V)
    (hA : ∀ u v, b u v = -b v u) (hN : ∀ u, (∀ v, b u v = 0) → u = 0) :
    SkewOp (pairingInModel S b) ∧ Function.Injective (pairingInModel S b) := by
  constructor
  · intro u v
    rw [real_inner_comm (pairingInModel S b v) u, pairingInModel_apply, pairingInModel_apply]
    exact hA _ _
  · apply operatorOfBilinear_injective
    intro u hu
    have hs : S u = 0 := hN _ (fun v => by
      have hv := hu (S.symm v)
      change b (S u) (S (S.symm v)) = 0 at hv
      rwa [S.apply_symm_apply] at hv)
    exact S.injective (hs.trans S.map_zero.symm)

theorem pairingInModel_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : F ≃L[ℝ] V) {s : Set X} {b : X → LinearMap.BilinForm ℝ V}
    (h : ∀ u v, ContDiffOn ℝ ∞ (fun x => b x u v) s) :
    ContDiffOn ℝ ∞ (fun x => pairingInModel S (b x)) s := by
  apply operatorOfBilinear_contDiffOn
  intro u v
  exact h (S u) (S v)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Simultaneous pullback of the metric and alternating pairings commutes
with the actual polar J. The change of coordinates need not be orthogonal
for the fixed Hilbert inner product. -/
theorem metricPolarJ_change (S : F ≃L[ℝ] F) (G W G' W' : Op F)
    (hG : SymmetricPositive G) (hW : SkewOp W) (hN : Function.Injective W)
    (hG' : SymmetricPositive G') (hW' : SkewOp W') (hN' : Function.Injective W')
    (hg : ∀ u v, metricPair G' u v = metricPair G (S u) (S v))
    (hw : ∀ u v, inner ℝ (W' u) v = inner ℝ (W (S u)) (S v)) :
    conjugation S.symm (metricPolarJ G W) = metricPolarJ G' W' := by
  let J := metricPolarJ G W
  let P := metricPolarP G W
  let j := conjugation S.symm J
  let p := conjugation S.symm P
  have hj (u : F) : S (j u) = J (S u) := S.apply_symm_apply _
  have hp (u : F) : S (p u) = P (S u) := S.apply_symm_apply _
  have h := metricPolar_spec G W hG hW hN
  have ho (u v : F) : metricPair G' (j u) (j v) = metricPair G' u v := by
    rw [hg,hg,hj,hj]
    exact h.2.1 _ _
  have hs (u v : F) : metricPair G' (p u) v = metricPair G' u (p v) := by
    rw [hg,hg,hp,hp]
    exact h.2.2.1 _ _
  have hpos (u : F) (hu : u ≠ 0) : 0 < metricPair G' (p u) u := by
    rw [hg,hp]
    exact h.2.2.2.1 _ (fun hh => hu (S.injective (hh.trans S.map_zero.symm)))
  have hf (u v : F) : metricPair G' (j (p u)) v = inner ℝ (W' u) v := by
    rw [hg,hw,hj,hp]
    exact h.2.2.2.2.1 _ _
  exact (metricPolar_unique G' W' j p hG' hW' hN' ho hs hpos hf).1

end CannasHarness.Smooth.BookAlmostSymplecticLinear

import CannasHarness.Chapter17ActualKodairaThurstonGridMeanValue
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The contradiction is on the actual four-coordinate fundamental cube.
It uses exact discrete face cancellation and the uniform estimates for
the actual signed, normalized alternating exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

noncomputable section
open Set Function
open scoped BigOperators ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktGridTrueSignedDerivative_continuous
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ContDiff ℝ 1 β) :
    Continuous (ktGridTrueSignedDerivative β) := by
  have hd := ktGridTruePartials_continuous β hβ
  unfold ktGridTrueSignedDerivative
  exact continuous_finsetSum Finset.univ fun q _ =>
    continuous_const.mul ((continuous_apply q).comp hd)

private theorem ktGrid_choose_small_even_mesh {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ((ktGridEvenSize k : ℕ) : ℝ)⁻¹ < δ := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k,?_⟩
  rw [← one_div]
  have hh : (k:ℝ)+1 ≤ (ktGridEvenSize k:ℝ) := by
    push_cast [ktGridEvenSize]
    linarith only [(show 0 ≤ (k:ℝ) by positivity)]
  exact (one_div_le_one_div_of_le (by positivity) hh).trans_lt hk

/-- A C¹ genuinely deck-compatible alternating three-covector on the
original covering cannot have its exterior derivative strictly positive
on the whole actual fundamental cube in the original complex frame. -/
theorem ktGrid_actual_no_strictly_positive_exterior_on_box
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (hs : ContDiff ℝ 1 β) (hβ : ktGridDeckInvariant 3 β) :
    ¬ ∀ w ∈ ktGridAmbientBox,
      0 < (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ β w)) ktGridBasis := by
  intro hz
  have hPos (w : KTComplex) (hw : w ∈ ktGridAmbientBox) :
      0 < ktGridTrueSignedDerivative β w := by
    rw [← ktGridTrueSignedDerivative_actual_exterior β hs w]
    exact hz w hw
  obtain ⟨v,hv,hmin⟩ := ktGridAmbientBox_isCompact.exists_isMinOn ktGridAmbientBox_nonempty
    (ktGridTrueSignedDerivative_continuous β hs).continuousOn
  let m := ktGridTrueSignedDerivative β v
  have hm : 0 < m := hPos v hv
  have he : 0 < m/8 := by positivity
  have hu := ktGridAmbientBox_isCompact.uniformContinuousOn_of_continuous
    (ktGridTruePartials_continuous β hs).continuousOn
  obtain ⟨δ,hδ,hcontrol⟩ := (Metric.uniformContinuousOn_iff.mp hu) (m/8) he
  obtain ⟨k,hk⟩ := ktGrid_choose_small_even_mesh hδ
  let n := ktGridEvenSize k
  have hCell (x : Fin 4 → Fin n) : 0 < ktGridSignedDifference β n x := by
    let z := ktGridMeshBase x
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr (ktGridEvenSize_pos k)
    have hzmem : z ∈ ktGridAmbientBox := by
      simpa [z] using ktGridMeshBase_line_mem_box (0 : Fin 4) x (t:=0)
        le_rfl (inv_nonneg.mpr hn.le)
    have herror (q : Fin 4) :
        |ktGridDirectionalDifference β n q x - ktGridTruePartials β z q| < m/8 := by
      obtain ⟨t,ht,htEq⟩ := ktGridDirectionalDifference_eq_derivative_some β hs n q x
      have hmem := ktGridMeshBase_line_mem_box q x ht.1.le ht.2.le
      have hdist : dist (z+t • ktGridBasis q) z < δ := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,ktGridBasis_norm,mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans hk
      have hc := hcontrol (z+t • ktGridBasis q) hmem z hzmem hdist
      have hq := (dist_pi_lt_iff he).mp hc q
      rw [Real.dist_eq] at hq
      rw [htEq]
      exact hq
    have h0 := abs_lt.mp (herror 0)
    have h1 := abs_lt.mp (herror 1)
    have h2 := abs_lt.mp (herror 2)
    have h3 := abs_lt.mp (herror 3)
    have hge : m ≤ ktGridTrueSignedDerivative β z := hmin hzmem
    norm_num [ktGridSignedDifference,ktGridTrueSignedDerivative,Fin.sum_univ_four] at hge ⊢
    linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hge,hm]
  let x₀ : Fin 4 → Fin n := fun _ => ⟨0,ktGridEvenSize_pos k⟩
  have hne : (Finset.univ : Finset (Fin 4 → Fin n)).Nonempty := ⟨x₀,Finset.mem_univ _⟩
  have hsum := Finset.sum_pos (s:=(Finset.univ : Finset (Fin 4 → Fin n)))
    (fun x _ => hCell x) hne
  rw [ktGrid_actual_oriented_sum_zero β hβ k] at hsum
  exact (lt_irrefl (0:ℝ)) hsum

#print axioms ktGridTrueSignedDerivative_continuous
#print axioms ktGrid_actual_no_strictly_positive_exterior_on_box

end CannasHarness.Ch17ActualKodairaThurston

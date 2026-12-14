import CannasHarness.Chapter17ActualHopfClockGridTelescoping
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! True scalar slot derivatives and the ordinary real mean-value
identity on each physical oriented edge of the original Hopf box. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

noncomputable section
open Set Function
open scoped ContDiff BigOperators

namespace CannasHarness.Ch17ActualHopf

def hopfClockGridStep (n : ℕ) (q : Fin 4) : ℝ :=
  hopfClockGridWidth q * (n:ℝ)⁻¹

theorem hopfClockGridStep_pos (n : ℕ) [NeZero n] (q : Fin 4) : 0 < hopfClockGridStep n q :=
  mul_pos (hopfClockGridWidth_pos q) (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))

theorem hopfClockGridStep_le (n : ℕ) (q : Fin 4) :
    hopfClockGridStep n q ≤ 2 * (n:ℝ)⁻¹ :=
  mul_le_mul_of_nonneg_right (hopfClockGridWidth_le_two q) (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem hopfClockGridCell_actual_volume (n : ℕ) :
    (∏ q : Fin 4, hopfClockGridStep n q) = 8/(n:ℝ)^4 := by
  rw [Fin.prod_univ_four]
  change (1*(n:ℝ)⁻¹)*(2*(n:ℝ)⁻¹)*(2*(n:ℝ)⁻¹)*(2*(n:ℝ)⁻¹) = 8/(n:ℝ)^4
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem hopfClockGridNode_succ (n m : ℕ) :
    hopfClockGridNode n (m+1) = hopfClockGridNode n m+(n:ℝ)⁻¹ := by
  simp only [hopfClockGridNode,Nat.cast_add,Nat.cast_one,add_div,one_div]

theorem hopfClockGridBase_actual_edge_mem {n : ℕ} [NeZero n]
    (q : Fin 4) (x : Fin 4 → Fin n) {s : ℝ} (hs : 0 ≤ s) (hSn : s ≤ hopfClockGridStep n q) :
    hopfClockGridBase x+s • hopfCubeClockBasis q ∈ HopfClockGridBox := by
  let u : Fin 4 → ℝ := fun i => hopfClockGridNode n (x i).val
  let w := hopfClockGridWidth q
  have hW : 0<w := hopfClockGridWidth_pos q
  have hN : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h0 (i : Fin 4) : 0 ≤ u i := div_nonneg (Nat.cast_nonneg _) hN.le
  have h1 (i : Fin 4) : u i+(n:ℝ)⁻¹ ≤ 1 := by
    unfold u hopfClockGridNode
    rw [← one_div,← add_div,div_le_iff₀ hN,one_mul]
    exact_mod_cast Nat.succ_le_of_lt (x i).isLt
  have hp : 0 ≤ s/w := div_nonneg hs hW.le
  have hq : s/w ≤ (n:ℝ)⁻¹ := by
    rw [div_le_iff₀ hW, mul_comm ((n:ℝ)⁻¹) w]
    exact hSn
  refine ⟨Fin.insertNth q (u q+s/w) (Fin.removeNth q u),⟨?_,?_⟩,?_⟩
  · change ∀ i, 0 ≤ Fin.insertNth q (u q+s/w) (Fin.removeNth q u) i
    rw [Fin.forall_iff_succAbove q]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    exact ⟨add_nonneg (h0 q) hp,fun j => h0 (q.succAbove j)⟩
  · change ∀ i, Fin.insertNth q (u q+s/w) (Fin.removeNth q u) i ≤ 1
    rw [Fin.forall_iff_succAbove q]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    exact ⟨(add_le_add (le_refl (u q)) hq).trans (h1 q),
      fun j => (le_add_of_nonneg_right (inv_nonneg.mpr hN.le)).trans (h1 (q.succAbove j))⟩
  · rw [hopfClockGridPoint_actual_line]
    have he : hopfClockGridWidth q * (s/w) = s := by
      rw [mul_comm,div_mul_cancel₀ _ hW.ne']
    rw [he]
    rfl

def hopfClockGridEvalScalar (B : HopfClockPlane → HopfClockAltThree)
    (q : Fin 4) (z : HopfClockPlane) : ℝ :=
  (B z) (hopfClockGridFaceFrame q)

def hopfClockGridTruePartials (B : HopfClockPlane → HopfClockAltThree)
    (z : HopfClockPlane) (q : Fin 4) : ℝ :=
  fderiv ℝ (hopfClockGridEvalScalar B q) z (hopfCubeClockBasis q)

theorem hopfClockGridEvalScalar_contDiff (B : HopfClockPlane → HopfClockAltThree)
    (hB : ContDiff ℝ 1 B) (q : Fin 4) : ContDiff ℝ 1 (hopfClockGridEvalScalar B q) :=
  (ContinuousAlternatingMap.apply ℝ HopfClockPlane ℝ (hopfClockGridFaceFrame q)).contDiff.comp hB

theorem hopfClockGridTruePartials_continuous (B : HopfClockPlane → HopfClockAltThree)
    (hB : ContDiff ℝ 1 B) : Continuous (hopfClockGridTruePartials B) :=
  continuous_pi fun q =>
    ((hopfClockGridEvalScalar_contDiff B hB q).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hopfClockGridTopDensity_actual_partials (B : HopfClockPlane → HopfClockAltThree)
    (hB : ContDiff ℝ 1 B) (z : HopfClockPlane) :
    hopfCubeClockTopDensity B z = ∑ q : Fin 4, (-1:ℝ)^q.val * hopfClockGridTruePartials B z q := by
  rw [hopfCubeClockTopDensity,hopfClockSignedExteriorThree,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hh := (ContinuousAlternatingMap.apply ℝ HopfClockPlane ℝ
    (hopfClockGridFaceFrame q)).hasFDerivAt.comp z ((hB.differentiable one_ne_zero z).hasFDerivAt)
  change HasFDerivAt (hopfClockGridEvalScalar B q) _ z at hh
  unfold hopfClockGridTruePartials
  rw [hh.fderiv,ContinuousLinearMap.comp_apply]
  simp only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul,
    ContinuousAlternatingMap.apply_apply,hopfClockGridFaceFrame]

theorem hopfClockGridTopDensity_continuous (B : HopfClockPlane → HopfClockAltThree)
    (hB : ContDiff ℝ 1 B) : Continuous (hopfCubeClockTopDensity B) := by
  have h : (hopfCubeClockTopDensity B) =
      fun z => ∑ q : Fin 4, (-1:ℝ)^q.val * hopfClockGridTruePartials B z q :=
    funext (hopfClockGridTopDensity_actual_partials B hB)
  rw [h]
  exact continuous_finsetSum Finset.univ fun q _ =>
    continuous_const.mul ((continuous_apply q).comp (hopfClockGridTruePartials_continuous B hB))

theorem hopfClockGridDirectionalDifference_eq_derivative_some
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B)
    (n : ℕ) [NeZero n] (q : Fin 4) (x : Fin 4 → Fin n) :
    ∃ s ∈ Ioo 0 (hopfClockGridStep n q), hopfClockGridDirectionalDifference B n q x =
      hopfClockGridTruePartials B (hopfClockGridBase x+s • hopfCubeClockBasis q) q := by
  let z := hopfClockGridBase x
  let f := hopfClockGridEvalScalar B q
  let l : ℝ → HopfClockPlane := fun s => z+s • hopfCubeClockBasis q
  let d := hopfClockGridStep n q
  have hF : ContDiff ℝ 1 f := hopfClockGridEvalScalar_contDiff B hB q
  have hl (s : ℝ) : HasDerivAt l (hopfCubeClockBasis q) s := by
    simpa [l] using ((hasDerivAt_id s).smul_const (hopfCubeClockBasis q)).const_add z
  have hd (s : ℝ) : HasDerivAt (f ∘ l) (hopfClockGridTruePartials B (l s) q) s :=
    ((hF.differentiable one_ne_zero (l s)).hasFDerivAt).comp_hasDerivAt s (hl s)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (f ∘ l)
    (fun s => hopfClockGridTruePartials B (l s) q) (hopfClockGridStep_pos n q)
    (hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun t _ => hd t)
  refine ⟨s,hs,?_⟩
  have h0 := hopfClockGridFacePoint_meshShift q x 0
  simp only [add_zero,mul_zero,zero_smul] at h0
  simp only [hopfClockGridDirectionalDifference, hopfClockGridFaceSlot,
    hopfClockGridNode_succ n (x q).val, hopfClockGridFacePoint_meshShift q x, h0]
  change ((n:ℝ)/hopfClockGridWidth q) * (f (l d)-f z) =
    hopfClockGridTruePartials B (l s) q
  have hl0 : l 0 = z := by simp [l]
  have hdInv : d⁻¹ = (n:ℝ) / hopfClockGridWidth q := by
    simp [d,hopfClockGridStep, div_eq_mul_inv, mul_comm]
  change hopfClockGridTruePartials B (l s) q = (f (l d)-f (l 0))/(d-0) at he
  rw [hl0,sub_zero,div_eq_mul_inv,hdInv,mul_comm] at he
  exact he.symm

#print axioms hopfClockGridStep_pos
#print axioms hopfClockGridStep_le
#print axioms hopfClockGridCell_actual_volume
#print axioms hopfClockGridBase_actual_edge_mem
#print axioms hopfClockGridTruePartials_continuous
#print axioms hopfClockGridTopDensity_actual_partials
#print axioms hopfClockGridTopDensity_continuous
#print axioms hopfClockGridDirectionalDifference_eq_derivative_some

end CannasHarness.Ch17ActualHopf

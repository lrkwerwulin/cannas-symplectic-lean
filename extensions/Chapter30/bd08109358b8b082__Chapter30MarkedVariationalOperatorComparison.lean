import CannasHarness.Chapter30MarkedOffmarkSpatialDerivative

/-! True stability of the actual Banach operator Picard solutions.
The difference of those solutions obeys its own inhomogeneous
linear equation; an attained norm maximum absorbs the small term. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedNativeVariationalCurve.operator_norm_le
    {A : ℝ → EndX} (H : MarkedNativeVariationalCurve A) {t : ℝ} (ht : t ∈ I) :
    ‖markedVariationalOperator A t‖ ≤ (5/4:ℝ) := by
  let P := markedVariationalOperator A t
  have hId := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
  have hN := H.deviation t ht
  have hOne := ht.2
  have h := norm_add_le (P-IdX) IdX
  rw [sub_add_cancel] at h
  change ‖P‖ ≤ _
  linarith only [h,hN,hOne,hId]

theorem MarkedNativeVariationalCurve.operator_time_estimate
    {A : ℝ → EndX} (H : MarkedNativeVariationalCurve A)
    (hA : ∀ t ∈ I, ‖A t‖ ≤ (1/8:ℝ))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖markedVariationalOperator A s-markedVariationalOperator A t‖ ≤ (5/32:ℝ)*‖s-t‖ := by
  have hV (u : ℝ) (hu : u ∈ I) : ‖(A u).comp (markedVariationalOperator A u)‖ ≤ (5/32:ℝ) := by
    calc
      _ ≤ ‖A u‖*‖markedVariationalOperator A u‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1/8:ℝ)*(5/4:ℝ) :=
        mul_le_mul (hA u hu) (H.operator_norm_le hu) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H.ode hV (convex_Icc 0 1) ht hs

/-- For the actual two solutions, with the same identity initial
operator, the coefficient change controls the entire closed clock
in operator norm, not just the pointwise action on vectors. -/
theorem MarkedNativeVariationalCurve.uniform_operator_comparison
    {A B : ℝ → EndX} (HA : MarkedNativeVariationalCurve A) (HB : MarkedNativeVariationalCurve B)
    (hB : ∀ t ∈ I, ‖B t‖ ≤ (1/8:ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ t ∈ I, ‖B t-A t‖ ≤ ε) :
    ∀ t ∈ I, ‖markedVariationalOperator B t-markedVariationalOperator A t‖ ≤ (10/7:ℝ)*ε := by
  let P := markedVariationalOperator A
  let Q := markedVariationalOperator B
  let Z : ℝ → EndX := fun t => Q t-P t
  have hZero : Z 0 = 0 := by
    change markedVariationalOperator B 0-markedVariationalOperator A 0 = 0
    rw [HA.initial,HB.initial,sub_self]
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt Z ((B t).comp (Z t)+(B t-A t).comp (P t)) I t := by
    have h := (HB.ode t ht).sub (HA.ode t ht)
    refine h.congr_deriv ?_
    change (B t).comp (Q t)-(A t).comp (P t) =
      (B t).comp (Q t-P t)+(B t-A t).comp (P t)
    rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
    abel
  have hC : ContinuousOn Z I := fun t ht => (hd t ht).continuousWithinAt
  have hNorm : ContinuousOn (fun t => ‖Z t‖) I := continuous_norm.comp_continuousOn hC
  have h0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hNorm
  let M := ‖Z u‖
  have hM (t : ℝ) (ht : t ∈ I) : ‖Z t‖ ≤ M := (isMaxOn_iff.mp hMax) t ht
  let C := (1/8:ℝ)*M+(5/4:ℝ)*ε
  have hV (t : ℝ) (ht : t ∈ I) : ‖(B t).comp (Z t)+(B t-A t).comp (P t)‖ ≤ C := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hB t ht) (hM t ht) (norm_nonneg _) (by norm_num))
    · calc
        _ ≤ ‖B t-A t‖*‖P t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ε*(5/4:ℝ) :=
          mul_le_mul (hAB t ht) (HA.operator_norm_le ht) (norm_nonneg _) hε
        _ = (5/4:ℝ)*ε := mul_comm _ _
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hV (convex_Icc 0 1) h0 hu
  have hu1 : ‖u-(0:ℝ)‖ ≤ 1 := by
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2
  have hC0 : 0 ≤ C := by
    dsimp only [C,M]
    positivity
  have hBound : M ≤ C := by
    rw [hZero,sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hC0 hu1)
  have hFin : M ≤ (10/7:ℝ)*ε := by
    dsimp only [C] at hBound
    linarith only [hBound]
  intro t ht
  exact (hM t ht).trans hFin

end Cannas.ActualCoisotropicAffine

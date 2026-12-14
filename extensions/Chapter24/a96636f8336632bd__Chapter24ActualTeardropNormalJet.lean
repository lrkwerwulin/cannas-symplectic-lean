import CannasHarness.Chapter24WeightedNegativeLevelSlice
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Asymptotics.Lemmas

/-! First jet at the center of the original weighted positive-pivot
slice, using the exact old ellipsoid and square-root pivot. At the
exceptional teardrop point the literal normal derivative is rotation
by a k-th root of unity on the original remaining complex coordinate.
No new quotient, metric cone circumference or orbifold atlas is
asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function Asymptotics
open scoped BigOperators

namespace CannasHarness.Chapter24ActualTeardropNormalJet
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice
open ContinuousLinearMap

variable {n : ℕ}

private theorem transverseEnergy_center_estimate (w : Fin n → ℕ) (i : Fin n)
    (v : Remaining i) :
    transverseEnergy w i v ≤
      (∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ)) * ‖v‖^2 := by
  rw [transverseEnergy,Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2)
    (Nat.cast_nonneg _)

private theorem pivot_center_mem (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hξ : ξ < 0) :
    (0 : Remaining i) ∈ openEllipsoid w i ξ := by
  change transverseEnergy w i (0 : Remaining i) < -2*ξ
  simp only [transverseEnergy,Pi.zero_apply,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
    mul_zero,Finset.sum_const_zero]
  linarith only [hξ]

/-- The original positive pivot changes only quadratically at the
center, directly by the weighted ellipsoid equation. In particular
this does not require compiling a square-root differentiation API. -/
theorem actualWeightedPivot_center_remainder
    (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) (hξ : ξ < 0)
    (v : Remaining i) (hv : v ∈ openEllipsoid w i ξ) :
    |pivotRadius w i ξ v - pivotRadius w i ξ 0| ≤
      ((∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ))/
        ((w i : ℝ)*pivotRadius w i ξ 0)) * ‖v‖^2 := by
  let R₀ := pivotRadius w i ξ 0
  let R := pivotRadius w i ξ v
  let W : ℝ := w i
  let C : ℝ := ∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ)
  have hW : 0 < W := by
    change (0 : ℝ) < (w i : ℝ)
    exact_mod_cast hi
  have h0 := pivot_center_mem w i ξ hξ
  have hR₀ : 0 < R₀ := pivotRadius_pos w i ξ hi ⟨0,h0⟩
  have hR : 0 < R := pivotRadius_pos w i ξ hi ⟨v,hv⟩
  have hE₀ : transverseEnergy w i (0 : Remaining i) = 0 := by simp [transverseEnergy]
  have hE : 0 ≤ transverseEnergy w i v := by
    unfold transverseEnergy
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hMono : R ≤ R₀ := by
    change Real.sqrt ((-2*ξ - transverseEnergy w i v)/W) ≤
      Real.sqrt ((-2*ξ - transverseEnergy w i 0)/W)
    rw [hE₀,sub_zero]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_self _ hE) hW.le)
  have hR₀s : W*R₀^2 = -2*ξ := by
    have h := pivotRadius_energy w i ξ hi ⟨0,h0⟩
    change W*R₀^2 = -2*ξ-transverseEnergy w i 0 at h
    rwa [hE₀,sub_zero] at h
  have hRs : W*R^2 = -2*ξ-transverseEnergy w i v :=
    pivotRadius_energy w i ξ hi ⟨v,hv⟩
  have hProd : W*(R₀+R)*(R₀-R) = transverseEnergy w i v := by
    calc
      _ = W*R₀^2-W*R^2 := by ring
      _ = _ := by rw [hR₀s,hRs]; ring
  change |R-R₀| ≤ (C/(W*R₀))*‖v‖^2
  rw [abs_of_nonpos (sub_nonpos.mpr hMono),neg_sub,div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hW hR₀)).mpr
  calc
    _ = (W*R₀)*(R₀-R) := mul_comm _ _
    _ ≤ W*(R₀+R)*(R₀-R) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR.le) hW.le) (sub_nonneg.mpr hMono)
    _ = transverseEnergy w i v := hProd
    _ ≤ _ := transverseEnergy_center_estimate w i v

/-- True scalar first derivative of the original square-root pivot at
the exceptional center; it is zero. -/
theorem actualWeightedPivot_radius_center_hasFDerivAt
    (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) (hξ : ξ < 0) :
    HasFDerivAt (pivotRadius w i ξ) (0 : Remaining i →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add,zero_apply,sub_zero]
  let C := (∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ)) / ((w i : ℝ)*pivotRadius w i ξ 0)
  have hO : (fun v => pivotRadius w i ξ v-pivotRadius w i ξ 0)
      =O[𝓝 (0 : Remaining i)] (fun v => ‖v‖^2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [(openEllipsoid_isOpen w i ξ).mem_nhds (pivot_center_mem w i ξ hξ)] with v hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖v‖)]
    exact actualWeightedPivot_center_remainder w i ξ hi hξ v hv
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by norm_num : (1:ℕ) < 2))

/-- The actual ambient embedding of the transverse tangent plane,
with zero in the original pivot coordinate. -/
def weightedNormalTangent (i : Fin n) : Remaining i →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin n =>
    if h : j=i then 0 else ContinuousLinearMap.proj (⟨j,h⟩ : {j : Fin n // j ≠ i})

theorem weightedNormalTangent_apply (i : Fin n) (v : Remaining i) :
    weightedNormalTangent i v = putPivot i 0 v := by
  funext j
  by_cases h:j=i <;> simp [weightedNormalTangent,putPivot,h]

/-- The genuine ambient representative of the accepted positive pivot
chart; on its true open ellipsoid it is literally the old fillPivot. -/
def actualWeightedFillAmbient (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (v : Remaining i) : Fin n → ℂ :=
  putPivot i (pivotRadius w i ξ v : ℂ) v

theorem actualWeightedFillAmbient_eq_original (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (hi : 0 < w i) (v : openEllipsoid w i ξ) :
    actualWeightedFillAmbient w i ξ v.val = (fillPivot w i ξ hi v).val.val := rfl

/-- Exact first jet of the literal positive-pivot ellipsoid embedding
at the exceptional center: no pivot component is introduced. -/
theorem actualWeightedFillAmbient_hasFDerivAt_normal
    (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) (hξ : ξ < 0) :
    HasFDerivAt (actualWeightedFillAmbient w i ξ) (weightedNormalTangent i) 0 := by
  apply hasFDerivAt_pi''
  intro j
  by_cases h : j=i
  · subst j
    have hProj : (ContinuousLinearMap.proj (R:=ℝ) i).comp (weightedNormalTangent i) =
        (0 : Remaining i →L[ℝ] ℂ) := by
      ext v
      simp [weightedNormalTangent_apply]
    rw [hProj]
    have h := Complex.ofRealCLM.hasFDerivAt.comp (0 : Remaining i)
      (actualWeightedPivot_radius_center_hasFDerivAt w i ξ hi hξ)
    simpa only [actualWeightedFillAmbient,putPivot_here,ContinuousLinearMap.comp_zero,
       Function.comp_def, Complex.ofRealCLM_apply] using h
  · let j' : {k : Fin n // k ≠ i} := ⟨j,h⟩
    have hProj : (ContinuousLinearMap.proj (R:=ℝ) j).comp (weightedNormalTangent i) =
        (ContinuousLinearMap.proj (R:=ℝ) j' : Remaining i →L[ℝ] ℂ) := by
      ext v
      simp [weightedNormalTangent_apply,putPivot_other i j h,j']
    rw [hProj]
    simpa only [actualWeightedFillAmbient,putPivot_other i j h] using
      (hasFDerivAt_apply (𝕜:=ℝ) j' (0:Remaining i))

/-- Exact preservation of the Euclidean normal quadratic form by the
actual ellipsoid jet; this is stronger than just a continuous inverse. -/
theorem actualWeightedNormalTangent_euclideanEnergy
    (i : Fin n) (v : Remaining i) :
    (∑ j, ‖weightedNormalTangent i v j‖^2) =
      ∑ j : {j : Fin n // j ≠ i}, ‖v j‖^2 := by
  have hForget : forgetPivot i (weightedNormalTangent i v) = v := by
    funext j
    change weightedNormalTangent i v j.val = _
    rw [weightedNormalTangent_apply,putPivot_other i j.val j.property]
  have h := sum_with_pivot (fun _ : Fin n => 1) i (weightedNormalTangent i v)
  rw [hForget] at h
  simpa [transverseEnergy,weightedNormalTangent_apply] using h

/-- The real linear map which is the derivative of the actual residual
transverse action, not an externally specified representation. -/
def actualResidualNormalLinear (w : Fin n → ℕ) (i : Fin n) (g : RadianGroup) :
    Remaining i →L[ℝ] Remaining i :=
  ContinuousLinearMap.pi fun j : {j : Fin n // j ≠ i} =>
    ((ContinuousLinearMap.mul ℝ ℂ) (circlePhase (w j.val • Multiplicative.toAdd g))).comp
      (ContinuousLinearMap.proj j)

theorem actualResidualNormal_hasFDerivAt
    (w : Fin n → ℕ) (i : Fin n) (g : RadianGroup) :
    HasFDerivAt (transverseRotate w i g) (actualResidualNormalLinear w i g) 0 :=
  (actualResidualNormalLinear w i g).hasFDerivAt

/-- Cannas §24.5 b005: on the actual (k,1) residual slice, the native
normal jet on the sole remaining complex coordinate is multiplication
by an actual k-th root of unity. The slice jet and Euclidean form are
verified independently above. -/
theorem actualTeardropExceptionalNormalJet
    (k : ℕ) (hk : 2 ≤ k)
    (g : RealResidual (![k,1] : Fin 2 → ℕ) (0 : Fin 2)) :
    ∃ m : ℕ, m < k ∧ ∀ v : Remaining (0 : Fin 2),
      fderiv ℝ (transverseRotate (![k,1] : Fin 2 → ℕ) (0:Fin 2) (g:RadianGroup)) 0 v
          ⟨1,by decide⟩ =
        Complex.exp (Complex.I * (((m : ℝ)/(k : ℝ)*(2*Real.pi) : ℝ) : ℂ)) * v ⟨1,by decide⟩ := by
  let w : Fin 2 → ℕ := ![k,1]
  let j : {j : Fin 2 // j ≠ 0} := ⟨1,by decide⟩
  have hw : w 0 = k := by simp [w]
  have h1 : w j.val = 1 := by simp [w,j]
  have hk' : 0 < w 0 := by rw [hw]; omega
  obtain ⟨m,hm,hm'⟩ := (mem_realResidual_iff_angles w 0 hk' (g:RadianGroup)).mp g.property
  refine ⟨m,hw ▸ hm,?_⟩
  intro v
  rw [(actualResidualNormal_hasFDerivAt w 0 (g:RadianGroup)).fderiv]
  change circlePhase (w j.val • Multiplicative.toAdd (g:RadianGroup)) * v j = _
  rw [h1,one_nsmul,← hm',circlePhase_cast,hw]
  rw [mul_comm (((m : ℝ)/(k : ℝ)*(2*Real.pi) : ℝ) : ℂ) Complex.I]

#print axioms actualWeightedPivot_center_remainder
#print axioms actualWeightedPivot_radius_center_hasFDerivAt
#print axioms actualWeightedFillAmbient_eq_original
#print axioms actualWeightedFillAmbient_hasFDerivAt_normal
#print axioms actualWeightedNormalTangent_euclideanEnergy
#print axioms actualResidualNormal_hasFDerivAt
#print axioms actualTeardropExceptionalNormalJet
end CannasHarness.Chapter24ActualTeardropNormalJet

import CannasHarness.Chapter16ActualProjectiveUnitaryHermitianKernel

/-! The genuine target normalized representative and its derivative
under an actual projective linear map. The correction term is vertical
at the non-normalized target representative and is kept explicitly. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1360000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold ContinuousLinearMap
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveLinearHyperplane
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots Ch16HW12Log

variable {d : ℕ}
local notation "V" => OrdinaryProjectiveModel
local notation "Q" => ActualOrdinaryProjective
local notation "S" => ordinaryProjectiveNormalizedRep
local notation "D" => ordinaryProjectiveNormalizedRepJet
local notation "T" => actualProjectiveLinearChart
local notation "Dom" => actualProjectiveLinearChartDomain

theorem actualProjectiveLinearChart_normalizedRep
    (U : V (d+1) ≃L[ℂ] V (d+1)) (i j : Fin (d+1))
    (z : V d) (hz : z ∈ Dom U i j) :
    (S j (T U i j z)).val = (U (S i z).val j)⁻¹ • U (S i z).val := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨u,hu⟩
  · subst k
    change (S j (T U i j z)).val j = (U (S i z).val j)⁻¹ * U (S i z).val j
    rw [ordinaryProjectiveNormalizedRep_pivot,inv_mul_cancel₀ hz]
  · subst k
    change (S j (T U i j z)).val (j.succAbove u) =
      (U (S i z).val j)⁻¹ * U (S i z).val (j.succAbove u)
    rw [ordinaryProjectiveNormalizedRep_transverse,actualProjectiveLinearChart,div_eq_mul_inv,mul_comm]

theorem actualProjectiveLinearChart_normalizedRep_fderiv
    (U : V (d+1) ≃L[ℂ] V (d+1)) (i j : Fin (d+1))
    (z u : V d) (hz : z ∈ Dom U i j) :
    let r := U (S i z).val
    let v := U (D i u)
    D j (fderiv ℝ (T U i j) z u) = (r j)⁻¹ • v + (-(v j / (r j)^2)) • r := by
  let Y (w : V d) : V (d+1) := U (S i w).val
  let c (w : V d) := Y w j
  let A := U.toContinuousLinearMap.comp (D i)
  let J := (actualProjectiveComplexCoordinate j).comp A
  have hY : HasFDerivAt Y A z :=
    U.toContinuousLinearMap.hasFDerivAt.comp z (ordinaryProjectiveNormalizedRep_val_hasFDerivAt i z)
  have hc : HasFDerivAt c J z :=
    (actualProjectiveComplexCoordinate j).hasFDerivAt.comp z hY
  have hc₀ : c z ≠ 0 := hz
  have hu := ((hasFDerivAt_inv hc₀).comp z hc).fun_smul hY
  have hT := (actualProjectiveLinearChart_contDiffAt U i j z hz).differentiableAt (by simp)
  have hZ := (ordinaryProjectiveNormalizedRep_val_hasFDerivAt j (T U i j z)).comp z hT.hasFDerivAt
  have he : (fun w => (S j (T U i j w)).val) =ᶠ[𝓝 z] fun w => (c w)⁻¹ • Y w := by
    filter_upwards [(actualProjectiveLinearChartDomain_open U i j).mem_nhds hz] with w hw
    exact actualProjectiveLinearChart_normalizedRep U i j w hw
  have hEq := he.fderiv_eq (𝕜 := ℂ)
  change (fderiv ℂ ((fun w : V d => (S j w).val) ∘ T U i j) z) =
    fderiv ℂ (fun w => (c w)⁻¹ • Y w) z at hEq
  change HasFDerivAt (fun w => (c w)⁻¹ • Y w)
    ((c z)⁻¹ • A + ((toSpanSingleton ℂ (-(c z ^ 2)⁻¹)).comp J).smulRight (Y z)) z at hu
  rw [hZ.fderiv,hu.fderiv] at hEq
  have hv := DFunLike.congr_fun hEq u
  change D j (fderiv ℝ (T U i j) z u) =
    (Y z j)⁻¹ • A u + (-(A u j / (Y z j)^2)) • Y z
  rw [hT.fderiv_restrictScalars ℝ]
  change D j (fderiv ℂ (T U i j) z u) = _
  have hn : c z = Y z j := rfl
  have hj : J u = A u j := rfl
  have hmul : (J u) * -((Y z j)^2)⁻¹ = -(A u j / (Y z j)^2) := by
    rw [hj,div_eq_mul_inv]
    ring
  have h' : D j (fderiv ℂ (T U i j) z u) =
      (Y z j)⁻¹ • A u + ((J u) * -((Y z j)^2)⁻¹) • Y z := by
    simpa only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul,hn] using hv
  exact h'.trans (congrArg (fun s : ℂ => (Y z j)⁻¹ • A u + s • Y z) hmul)

theorem actualProjectiveUnitary_preserves_affineFS
    (U : V (d+1+1) ≃L[ℂ] V (d+1+1)) (hU : PreservesHomogeneousHermitian U)
    (i j : Fin (d+1+1)) (z u v : V (d+1)) (hz : z ∈ Dom U i j) :
    hw12ActualAmbientFS (T U i j z)
      ![fderiv ℝ (T U i j) z u,fderiv ℝ (T U i j) z v] = hw12ActualAmbientFS z ![u,v] := by
  let r := U (S i z).val
  have hrj : r j ≠ 0 := hz
  have hr : r ≠ 0 := fun h => hrj (congrFun h j)
  rw [hw12ActualAmbientFS_same_homogeneousKernel j,
    hw12ActualAmbientFS_same_homogeneousKernel i,
    actualProjectiveLinearChart_normalizedRep U i j z hz,
    actualProjectiveLinearChart_normalizedRep_fderiv U i j z u hz,
    actualProjectiveLinearChart_normalizedRep_fderiv U i j z v hz]
  change (homogeneousFSKernel ((r j)⁻¹ • r)
      ((r j)⁻¹ • U (D i u) + (-(U (D i u) j / (r j)^2)) • r)
      ((r j)⁻¹ • U (D i v) + (-(U (D i v) j / (r j)^2)) • r)).im = _
  rw [homogeneousFSKernel_normalize _ _ _ hr _ _ _ (inv_ne_zero hrj),
    homogeneousFSKernel_projectiveUnitary U hU]

@[reducible] local instance instUnitaryFSProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n
local notation "I" => 𝓘(ℝ,V (d+1))
local instance (n : ℕ) : IsManifold 𝓘(ℝ,V (n+1)) ∞ (Q (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

theorem actualProjectiveLinearMap_mfderiv_chartInverse
    (U : V (d+1+1) ≃L[ℂ] V (d+1+1))
    (i j : Fin (d+1+1)) (z : V (d+1)) (hz : z ∈ Dom U i j) :
    let e := ordinaryStdChart i
    let E := ordinaryStdChart j
    (mfderiv I I (actualProjectiveLinearMap U) (e.symm z)).comp
      (mfderiv I I (e.symm : V (d+1) → Q (d+1)) z) =
    (mfderiv I I (E.symm : V (d+1) → Q (d+1)) (T U i j z)).comp
      (fderiv ℝ (T U i j) z) := by
  let e := ordinaryStdChart i
  let E := ordinaryStdChart j
  let P := actualProjectiveLinearMap U
  let C := T U i j
  let df (f : V (d+1) → Q (d+1)) : V (d+1) →L[ℝ] V (d+1) := mfderiv I I f z
  have he : P ∘ (e.symm : V (d+1) → Q (d+1)) =ᶠ[𝓝 z] (E.symm : V (d+1) → Q (d+1)) ∘ C := by
    filter_upwards [(actualProjectiveLinearChartDomain_open U i j).mem_nhds hz] with w hw
    exact (actualProjectiveLinearChart_inverse_eq U i j w hw).symm
  have hP := (actualProjectiveLinearMap_real_smooth U).mdifferentiable (by simp) (e.symm z)
  have hei := (hw12ActualProjectivePivot_inverse_contMDiff i).mdifferentiable (by simp) z
  have hEj := (hw12ActualProjectivePivot_inverse_contMDiff j).mdifferentiable (by simp) (C z)
  have hCd : DifferentiableAt ℝ C z :=
    ((actualProjectiveLinearChart_contDiffAt U i j z hz).differentiableAt (by simp)).restrictScalars ℝ
  have hC : MDifferentiableAt I I C z := hCd.mdifferentiableAt
  have h₁ : df (P ∘ (e.symm : V (d+1) → Q (d+1))) =
      (mfderiv I I P (e.symm z)).comp (mfderiv I I (e.symm : V (d+1) → Q (d+1)) z) :=
    mfderiv_comp z hP hei
  have h₂ : df ((E.symm : V (d+1) → Q (d+1)) ∘ C) =
      (mfderiv I I (E.symm : V (d+1) → Q (d+1)) (C z)).comp (fderiv ℝ C z) :=
    (mfderiv_comp z hEj hC).trans (congrArg (fun A : V (d+1) →L[ℝ] V (d+1) =>
      (mfderiv I I (E.symm : V (d+1) → Q (d+1)) (C z)).comp A) mfderiv_eq_fderiv)
  have h₃ : df (P ∘ (e.symm : V (d+1) → Q (d+1))) =
      df ((E.symm : V (d+1) → Q (d+1)) ∘ C) := he.mfderiv_eq
  exact h₁.symm.trans (h₃.trans h₂)

#print axioms actualProjectiveLinearChart_normalizedRep
#print axioms actualProjectiveLinearChart_normalizedRep_fderiv
#print axioms actualProjectiveUnitary_preserves_affineFS
#print axioms actualProjectiveLinearMap_mfderiv_chartInverse
end CannasHarness.Ch16ProjectiveLinearHyperplane

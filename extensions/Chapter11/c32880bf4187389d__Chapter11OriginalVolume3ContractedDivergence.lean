import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Cannas §11.3, printed p.65, physical p.73 b010:
the true coordinate exterior derivative of a contracted 3-volume.
This uses the same alternatize/fderiv expression as Mathlib's extDeriv,
without importing the presently unavailable aggregate module. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

abbrev X3 := Fin 3 → ℝ
abbrev Top3 := X3 [⋀^Fin 3]→L[ℝ] ℝ
abbrev Two3 := X3 [⋀^Fin 2]→L[ℝ] ℝ

def coordinateBasis3 : Module.Basis (Fin 3) ℝ X3 := Pi.basisFun ℝ (Fin 3)

theorem coordinate_basis3_apply (i j : Fin 3) :
    coordinateBasis3 i j = if j = i then 1 else 0 := by
  simp [coordinateBasis3,Pi.basisFun_apply,Pi.single_apply]

def actualStandard3Volume : Top3 :=
  { toAlternatingMap := Matrix.detRowAlternating
    cont := (continuous_id (X := Matrix (Fin 3) (Fin 3) ℝ)).matrix_det }

theorem actual_standard3_volume_eq_det (w : Fin 3 → X3) :
    actualStandard3Volume w = Matrix.det w := rfl

theorem coordinate_rows3_is_one :
    Matrix.of (fun i j => coordinateBasis3 i j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  change coordinateBasis3 i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  rw [Matrix.one_apply,coordinate_basis3_apply]
  by_cases h : i = j
  · subst j
    rfl
  · rw [if_neg (Ne.symm h),if_neg h]

theorem actual_standard3_volume_on_coordinate_basis :
    actualStandard3Volume coordinateBasis3 = 1 := by
  change Matrix.det (Matrix.of (fun i j => coordinateBasis3 i j)) = 1
  exact (congrArg Matrix.det coordinate_rows3_is_one).trans Matrix.det_one

theorem actual_left_contraction3_signed_omitted_basis (w : X3) (i : Fin 3) :
    ((-1 : ℝ)^(i : ℕ)) * actualStandard3Volume.curryLeft w (Fin.removeNth i coordinateBasis3)
      = w i := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,actual_standard3_volume_eq_det,Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases i
  · change (-1 : ℝ)^0 *
      (w 0 * coordinateBasis3 1 1 * coordinateBasis3 2 2 -
       w 0 * coordinateBasis3 1 2 * coordinateBasis3 2 1 -
       w 1 * coordinateBasis3 1 0 * coordinateBasis3 2 2 +
       w 1 * coordinateBasis3 1 2 * coordinateBasis3 2 0 +
       w 2 * coordinateBasis3 1 0 * coordinateBasis3 2 1 -
       w 2 * coordinateBasis3 1 1 * coordinateBasis3 2 0) = w 0
    norm_num [coordinate_basis3_apply,h01,h01.symm,h02,h02.symm,h12,h12.symm]
  · change (-1 : ℝ)^1 *
      (w 0 * coordinateBasis3 0 1 * coordinateBasis3 2 2 -
       w 0 * coordinateBasis3 0 2 * coordinateBasis3 2 1 -
       w 1 * coordinateBasis3 0 0 * coordinateBasis3 2 2 +
       w 1 * coordinateBasis3 0 2 * coordinateBasis3 2 0 +
       w 2 * coordinateBasis3 0 0 * coordinateBasis3 2 1 -
       w 2 * coordinateBasis3 0 1 * coordinateBasis3 2 0) = w 1
    norm_num [coordinate_basis3_apply,h01,h01.symm,h02,h02.symm,h12,h12.symm]
  · change (-1 : ℝ)^2 *
      (w 0 * coordinateBasis3 0 1 * coordinateBasis3 1 2 -
       w 0 * coordinateBasis3 0 2 * coordinateBasis3 1 1 -
       w 1 * coordinateBasis3 0 0 * coordinateBasis3 1 2 +
       w 1 * coordinateBasis3 0 2 * coordinateBasis3 1 0 +
       w 2 * coordinateBasis3 0 0 * coordinateBasis3 1 1 -
       w 2 * coordinateBasis3 0 1 * coordinateBasis3 1 0) = w 2
    norm_num [coordinate_basis3_apply,h01,h01.symm,h02,h02.symm,h12,h12.symm]

def actualVolume3 (g : X3 → ℝ) (p : X3) : Top3 := g p • actualStandard3Volume

def actualContractedVolume3 (g : X3 → ℝ) (v : X3 → X3) (p : X3) : Two3 :=
  actualStandard3Volume.curryLeft (g p • v p)

theorem actual_contract_is_left_insertion_into_given_volume
    (g : X3 → ℝ) (v : X3 → X3) (p : X3) :
    actualContractedVolume3 g v p = (actualVolume3 g p).curryLeft (v p) := by
  ext u
  simp [actualContractedVolume3,actualVolume3,ContinuousAlternatingMap.curryLeft_apply_apply]

def actualContractedVolume3Exterior (g : X3 → ℝ) (v : X3 → X3) (p : X3) : Top3 :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (actualContractedVolume3 g v) p)

def actualWeightedDivergence3 (g : X3 → ℝ) (v : X3 → X3) (p : X3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun x => g x • v x) p (coordinateBasis3 i)) i

theorem actual_contract_exterior_on_coordinate_basis_eq_weighted_divergence
    (g : X3 → ℝ) (v : X3 → X3) (p : X3)
    (hW : DifferentiableAt ℝ (fun x => g x • v x) p) :
    actualContractedVolume3Exterior g v p coordinateBasis3 = actualWeightedDivergence3 g v p := by
  let K : X3 →L[ℝ] Two3 := actualStandard3Volume.curryLeft
  let w : X3 → X3 := fun x => g x • v x
  have hd : HasFDerivAt (actualContractedVolume3 g v) (K.comp (fderiv ℝ w p)) p :=
    K.hasFDerivAt.comp p hW.hasFDerivAt
  rw [actualContractedVolume3Exterior,hd.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [K,w,ContinuousLinearMap.comp_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using
    actual_left_contraction3_signed_omitted_basis (fderiv ℝ w p (coordinateBasis3 i)) i

theorem actual_contract_exterior_is_true_top_form_divergence
    (g : X3 → ℝ) (v : X3 → X3) (p : X3)
    (hW : DifferentiableAt ℝ (fun x => g x • v x) p) :
    actualContractedVolume3Exterior g v p = actualWeightedDivergence3 g v p • actualStandard3Volume := by
  have hC := actual_contract_exterior_on_coordinate_basis_eq_weighted_divergence g v p hW
  have hΩ : actualStandard3Volume.toAlternatingMap = coordinateBasis3.det := by
    have h := actualStandard3Volume.toAlternatingMap.eq_smul_basis_det coordinateBasis3
    change actualStandard3Volume.toAlternatingMap =
      actualStandard3Volume coordinateBasis3 • coordinateBasis3.det at h
    rw [actual_standard3_volume_on_coordinate_basis,one_smul] at h
    exact h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (actualContractedVolume3Exterior g v p).toAlternatingMap =
    actualWeightedDivergence3 g v p • actualStandard3Volume.toAlternatingMap
  calc
    _ = actualContractedVolume3Exterior g v p coordinateBasis3 • coordinateBasis3.det :=
      (actualContractedVolume3Exterior g v p).toAlternatingMap.eq_smul_basis_det coordinateBasis3
    _ = _ := by rw [hC,hΩ]

theorem actual_contracted_volume_closed_at_iff_weighted_divergence_zero
    (g : X3 → ℝ) (v : X3 → X3) (p : X3)
    (hW : DifferentiableAt ℝ (fun x => g x • v x) p) :
    actualContractedVolume3Exterior g v p = 0 ↔ actualWeightedDivergence3 g v p = 0 := by
  constructor
  · intro h
    rw [← actual_contract_exterior_on_coordinate_basis_eq_weighted_divergence g v p hW,h]
    rfl
  · intro h
    rw [actual_contract_exterior_is_true_top_form_divergence g v p hW,h,zero_smul]

#print axioms actual_left_contraction3_signed_omitted_basis
#print axioms actual_contract_is_left_insertion_into_given_volume
#print axioms actual_contract_exterior_is_true_top_form_divergence
#print axioms actual_contracted_volume_closed_at_iff_weighted_divergence_zero
end CannasHarness.Smooth.Ch11OriginalVolumeContraction

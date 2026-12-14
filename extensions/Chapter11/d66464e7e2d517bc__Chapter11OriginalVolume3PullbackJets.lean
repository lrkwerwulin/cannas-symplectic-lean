import CannasHarness.Chapter11OriginalVolume3ContractedDivergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Actual volume pullback by a native real coordinate family: the
infinitesimal determinant is proved by the literal three-by-three formula.
This file uses actual temporal and spatial jets; a separate file
supplies their relation for a jointly C² family based at the identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

theorem actual_det3_derivative_at_identity
    (A : ℝ → Mat3) (B : Mat3) (h0 : A 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) (∑ i : Fin 3, B i i) 0 := by
  let T (i j k l m n : Fin 3) : ℝ → ℝ := fun t => A t i j * A t k l * A t m n
  let Dt (i j k l m n : Fin 3) : ℝ :=
    (B i j * A 0 k l + A 0 i j * B k l) * A 0 m n + A 0 i j * A 0 k l * B m n
  have ht (i j k l m n : Fin 3) : HasDerivAt (T i j k l m n) (Dt i j k l m n) 0 :=
    HasDerivAt.mul (HasDerivAt.mul (h i j) (h k l)) (h m n)
  have hF : (fun t => (A t).det) =
      T 0 0 1 1 2 2 - T 0 0 1 2 2 1 - T 0 1 1 0 2 2 +
      T 0 1 1 2 2 0 + T 0 2 1 0 2 1 - T 0 2 1 1 2 0 :=
    funext fun t => Matrix.det_fin_three (A t)
  have hCoef : Dt 0 0 1 1 2 2 - Dt 0 0 1 2 2 1 - Dt 0 1 1 0 2 2 +
      Dt 0 1 1 2 2 0 + Dt 0 2 1 0 2 1 - Dt 0 2 1 1 2 0 = ∑ i : Fin 3, B i i := by
    simp +decide [Dt,h0,Matrix.one_apply,Fin.sum_univ_three]
  rw [hF,← hCoef]
  exact HasDerivAt.sub (HasDerivAt.add (HasDerivAt.add
    (HasDerivAt.sub (HasDerivAt.sub (ht 0 0 1 1 2 2) (ht 0 0 1 2 2 1)) (ht 0 1 1 0 2 2))
    (ht 0 1 1 2 2 0)) (ht 0 2 1 0 2 1)) (ht 0 2 1 1 2 0)

def actualJacobianRows3 (F : X3 → X3) (p : X3) : Mat3 :=
  Matrix.of (fun i j => (fderiv ℝ F p (coordinateBasis3 i)) j)

def actualPullbackVolume3 (g : X3 → ℝ) (φ : ℝ → X3 → X3)
    (t : ℝ) (p : X3) : Top3 :=
  (actualVolume3 g (φ t p)).compContinuousLinearMap (fderiv ℝ (φ t) p)

def actualVolumeDensityInPullback3 (g : X3 → ℝ) (φ : ℝ → X3 → X3)
    (t : ℝ) (p : X3) : ℝ := g (φ t p) * (actualJacobianRows3 (φ t) p).det

theorem actual_pullback_volume_on_basis
    (g : X3 → ℝ) (φ : ℝ → X3 → X3) (t : ℝ) (p : X3) :
    actualPullbackVolume3 g φ t p coordinateBasis3 =
      actualVolumeDensityInPullback3 g φ t p := rfl

theorem actual_top3_form_eq_coefficient_times_standard_volume (ω : Top3) :
    ω = ω coordinateBasis3 • actualStandard3Volume := by
  have hΩ : actualStandard3Volume.toAlternatingMap = coordinateBasis3.det := by
    have h := actualStandard3Volume.toAlternatingMap.eq_smul_basis_det coordinateBasis3
    change actualStandard3Volume.toAlternatingMap =
      actualStandard3Volume coordinateBasis3 • coordinateBasis3.det at h
    rw [actual_standard3_volume_on_coordinate_basis,one_smul] at h
    exact h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change ω.toAlternatingMap = ω coordinateBasis3 • actualStandard3Volume.toAlternatingMap
  rw [hΩ]
  exact ω.toAlternatingMap.eq_smul_basis_det coordinateBasis3

theorem actual_pullback_volume_is_its_density_times_standard3
    (g : X3 → ℝ) (φ : ℝ → X3 → X3) (t : ℝ) (p : X3) :
    actualPullbackVolume3 g φ t p =
      actualVolumeDensityInPullback3 g φ t p • actualStandard3Volume := by
  rw [← actual_pullback_volume_on_basis]
  exact actual_top3_form_eq_coefficient_times_standard_volume _

theorem actual_weighted_divergence3_product_expansion
    (g : X3 → ℝ) (v : X3 → X3) (p : X3) (g' : X3 →L[ℝ] ℝ)
    (v' : X3 →L[ℝ] X3) (hg : HasFDerivAt g g' p) (hv : HasFDerivAt v v' p) :
    actualWeightedDivergence3 g v p =
      g' (v p) + g p * (∑ i : Fin 3, v' (coordinateBasis3 i) i) := by
  have hD : HasFDerivAt (fun x => g x • v x)
      (g p • v' + g'.smulRight (v p)) p := hg.smul hv
  have hBasis : (∑ i : Fin 3, (v p i) • coordinateBasis3 i) = v p := by
    simpa only [coordinateBasis3, Pi.basisFun_repr] using (coordinateBasis3.sum_repr (v p))
  have hG : (∑ i : Fin 3, g' (coordinateBasis3 i) * v p i) = g' (v p) := by
    calc
      _ = g' (∑ i : Fin 3, (v p i) • coordinateBasis3 i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = g' (v p) := congrArg g' hBasis
  unfold actualWeightedDivergence3
  rw [hD.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hG]
  exact add_comm _ _

theorem actual_pullback_volume_derivative_from_exact_jets
    (g : X3 → ℝ) (φ : ℝ → X3 → X3) (v : X3 → X3) (p : X3)
    (g' : X3 →L[ℝ] ℝ) (v' : X3 →L[ℝ] X3)
    (hg : HasFDerivAt g g' p) (hv : HasFDerivAt v v' p) (h0 : φ 0 = id)
    (hP : HasDerivAt (fun t => φ t p) (v p) 0)
    (hJ : ∀ i j, HasDerivAt (fun t => actualJacobianRows3 (φ t) p i j)
      (v' (coordinateBasis3 i) j) 0) :
    HasDerivAt (fun t => actualPullbackVolume3 g φ t p)
      (actualContractedVolume3Exterior g v p) 0 := by
  let J : ℝ → Mat3 := fun t => actualJacobianRows3 (φ t) p
  let B : Mat3 := fun i j => v' (coordinateBasis3 i) j
  have hp0 : φ 0 p = p := congrFun h0 p
  have hJ0 : J 0 = 1 := by
    change actualJacobianRows3 (φ 0) p = 1
    rw [h0,actualJacobianRows3,fderiv_id]
    exact coordinate_rows3_is_one
  have hA : HasDerivAt (fun t => g (φ t p)) (g' (v p)) 0 :=
    (show HasFDerivAt g g' (φ 0 p) by simpa only [hp0] using hg).comp_hasDerivAt 0 hP
  have hd := hA.mul (actual_det3_derivative_at_identity J B hJ0 hJ)
  have hDensity : HasDerivAt (fun t => actualVolumeDensityInPullback3 g φ t p)
      (actualWeightedDivergence3 g v p) 0 := by
    rw [actual_weighted_divergence3_product_expansion g v p g' v' hg hv]
    change HasDerivAt ((fun t => g (φ t p)) * fun t => (J t).det)
      (g' (v p) + g p * (∑ i : Fin 3, B i i)) 0
    simpa only [hJ0,Matrix.det_one,mul_one,hp0] using hd
  have hForm := hDensity.smul (hasDerivAt_const (0 : ℝ) actualStandard3Volume)
  change HasDerivAt (fun t => actualVolumeDensityInPullback3 g φ t p • actualStandard3Volume)
    (actualVolumeDensityInPullback3 g φ 0 p • 0 +
      actualWeightedDivergence3 g v p • actualStandard3Volume) 0 at hForm
  have hEq : (fun t => actualPullbackVolume3 g φ t p) =
      fun t => actualVolumeDensityInPullback3 g φ t p • actualStandard3Volume :=
    funext fun t => actual_pullback_volume_is_its_density_times_standard3 g φ t p
  rw [hEq,actual_contract_exterior_is_true_top_form_divergence g v p (hg.smul hv).differentiableAt]
  simpa only [smul_zero,zero_add] using hForm

#print axioms actual_det3_derivative_at_identity
#print axioms actual_pullback_volume_is_its_density_times_standard3
#print axioms actual_weighted_divergence3_product_expansion
#print axioms actual_pullback_volume_derivative_from_exact_jets
end CannasHarness.Smooth.Ch11OriginalVolumeContraction

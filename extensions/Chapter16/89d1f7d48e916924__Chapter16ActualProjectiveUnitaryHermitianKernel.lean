import CannasHarness.Chapter16ActualComplexLinearProjectiveAutomorphism
import CannasHarness.Chapter16ActualFSAffineStrictPositivity
import Mathlib.Algebra.BigOperators.Fin

/-! Explicit homogeneous Hermitian readout of the already normalized
actual affine Fubini–Study form. Simultaneous scaling and addition of
vertical tangent lifts do not change this readout. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace
namespace CannasHarness.Ch16ProjectiveLinearHyperplane
open Chapter24ActualOrdinaryProjectiveAtlas Ch16HW12Log Ch17ActualKahlerProduct

variable {m d : ℕ}
local notation "V" => OrdinaryProjectiveModel
local notation "H" => homogeneousHermitian
local notation "h" => hw12FSFiniteHermitian
local notation "S" => ordinaryProjectiveNormalizedRep
local notation "D" => ordinaryProjectiveNormalizedRepJet

theorem homogeneousHermitian_smul_left (a : ℂ) (z u : V m) :
    H (a • z) u = conj a * H z u := by
  simp only [homogeneousHermitian,map_smul,inner_smul_left]

theorem homogeneousHermitian_smul_right (a : ℂ) (z u : V m) :
    H z (a • u) = a * H z u := by
  simp only [homogeneousHermitian,map_smul,inner_smul_right]

theorem homogeneousHermitian_add_left (z u v : V m) :
    H (z+u) v = H z v + H u v := by
  simp only [homogeneousHermitian,map_add,inner_add_left]

theorem homogeneousHermitian_add_right (z u v : V m) :
    H z (u+v) = H z u + H z v := by
  simp only [homogeneousHermitian,map_add,inner_add_right]

theorem homogeneousHermitian_self_ne_zero (z : V m) (hz : z ≠ 0) : H z z ≠ 0 := by
  unfold homogeneousHermitian
  exact inner_self_ne_zero.mpr (fun h₀ =>
    hz ((projectiveEuclideanEquiv m).injective (h₀.trans (map_zero _).symm)))

theorem hw12FSFiniteHermitian_conj_swap (z u : V (d+1)) :
    h z u = conj (h u z) := by
  have Hc (x y : V (d+1)) : h x y = H x y := (homogeneousHermitian_finite x y).symm
  rw [Hc z u, Hc u z]
  exact (inner_conj_symm (projectiveEuclideanEquiv (d+1) z)
    (projectiveEuclideanEquiv (d+1) u)).symm

/-- A complex coefficient readout, not a separate form on a replacement quotient. -/
def homogeneousFSKernel (z u v : V m) : ℂ :=
  H u v / H z z - (H u z * H z v) / (H z z)^2

theorem homogeneousFSKernel_projectiveUnitary (U : V m ≃L[ℂ] V m)
    (hU : PreservesHomogeneousHermitian U) (z u v : V m) :
    homogeneousFSKernel (U z) (U u) (U v) = homogeneousFSKernel z u v := by
  change ∀ x y, H (U x) (U y) = H x y at hU
  simp only [homogeneousFSKernel,hU]

theorem homogeneousFSKernel_add_vertical (z u v : V m) (hz : z ≠ 0) (a b : ℂ) :
    homogeneousFSKernel z (u+a • z) (v+b • z) = homogeneousFSKernel z u v := by
  simp only [homogeneousFSKernel,homogeneousHermitian_add_left,homogeneousHermitian_add_right,
    homogeneousHermitian_smul_left,homogeneousHermitian_smul_right]
  field_simp [homogeneousHermitian_self_ne_zero z hz]
  ring

theorem homogeneousFSKernel_scale (z u v : V m) (hz : z ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    homogeneousFSKernel (a • z) (a • u) (a • v) = homogeneousFSKernel z u v := by
  have hac : conj a ≠ 0 := fun h₀ => ha (by simpa using congrArg (starRingEnd ℂ) h₀)
  simp only [homogeneousFSKernel,homogeneousHermitian_smul_left,homogeneousHermitian_smul_right]
  field_simp [homogeneousHermitian_self_ne_zero z hz,ha,hac]

theorem homogeneousFSKernel_normalize (z u v : V m) (hz : z ≠ 0) (a b c : ℂ) (ha : a ≠ 0) :
    homogeneousFSKernel (a • z) (a • u+b • z) (a • v+c • z) = homogeneousFSKernel z u v := by
  have az : a • z ≠ 0 := smul_ne_zero ha hz
  have hu : a • u+b • z = a • u+(b/a) • (a • z) := by rw [smul_smul,div_mul_cancel₀ _ ha]
  have hv : a • v+c • z = a • v+(c/a) • (a • z) := by rw [smul_smul,div_mul_cancel₀ _ ha]
  rw [hu,hv,homogeneousFSKernel_add_vertical _ _ _ az,homogeneousFSKernel_scale _ _ _ hz a ha]

theorem homogeneousHermitian_pivotJetJet (i : Fin (d+1+1)) (u v : V (d+1)) :
    H (D i u) (D i v) = h u v := by
  rw [homogeneousHermitian_finite,Fin.sum_univ_succAbove _ i]
  simp only [ordinaryProjectiveNormalizedRepJet_pivot,ordinaryProjectiveNormalizedRepJet_transverse,
    mul_zero,zero_add,hw12FSFiniteHermitian]

theorem homogeneousHermitian_pivotRepJet (i : Fin (d+1+1)) (z u : V (d+1)) :
    H (S i z).val (D i u) = h z u := by
  rw [homogeneousHermitian_finite,Fin.sum_univ_succAbove _ i]
  simp only [ordinaryProjectiveNormalizedRep_pivot,ordinaryProjectiveNormalizedRepJet_pivot,
    ordinaryProjectiveNormalizedRep_transverse,ordinaryProjectiveNormalizedRepJet_transverse,
    mul_zero,zero_add,hw12FSFiniteHermitian]

theorem homogeneousHermitian_pivotJetRep (i : Fin (d+1+1)) (z u : V (d+1)) :
    H (D i u) (S i z).val = h u z := by
  rw [homogeneousHermitian_finite,Fin.sum_univ_succAbove _ i]
  simp only [ordinaryProjectiveNormalizedRep_pivot,ordinaryProjectiveNormalizedRepJet_pivot,
    ordinaryProjectiveNormalizedRep_transverse,ordinaryProjectiveNormalizedRepJet_transverse,
    map_zero,zero_mul,zero_add,hw12FSFiniteHermitian]

theorem homogeneousHermitian_pivotRepSelf (i : Fin (d+1+1)) (z : V (d+1)) :
    H (S i z).val (S i z).val = (hw12FSAffineDenominator z : ℂ) := by
  rw [homogeneousHermitian_finite,Fin.sum_univ_succAbove _ i]
  simp only [ordinaryProjectiveNormalizedRep_pivot,ordinaryProjectiveNormalizedRep_transverse,
    map_one,mul_one,hw12FSAffineDenominator,Complex.ofReal_add,Complex.ofReal_one,
    hw12OriginalAffineSquareSum,Complex.ofReal_sum,add_comm _ (1 : ℂ)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,Complex.mul_conj]

theorem hw12ActualAmbientFS_finiteHermitian_im (z u v : V (d+1)) :
    hw12ActualAmbientFS z ![u,v] =
      ((h u v).im / hw12FSAffineDenominator z) -
        ((h u z * h z v).im / (hw12FSAffineDenominator z)^2) := by
  rw [hw12ActualAmbientFS_Hessian_value,hw12FSAffinePotential_Hessian,hw12FSAffinePotential_Hessian]
  simp only [hw12FSFiniteHermitian_modelJ_right,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  have hIm : (h v u).im = -(h u v).im := by rw [hw12FSFiniteHermitian_conj_swap v u,Complex.conj_im]
  rw [hIm,hw12FSFiniteHermitian_conj_swap u z]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem hw12ActualAmbientFS_same_homogeneousKernel
    (i : Fin (d+1+1)) (z u v : V (d+1)) :
    hw12ActualAmbientFS z ![u,v] = (homogeneousFSKernel (S i z).val (D i u) (D i v)).im := by
  rw [hw12ActualAmbientFS_finiteHermitian_im,homogeneousFSKernel,
    homogeneousHermitian_pivotJetJet,homogeneousHermitian_pivotRepJet,homogeneousHermitian_pivotJetRep,
    homogeneousHermitian_pivotRepSelf,← Complex.ofReal_pow]
  simp only [Complex.sub_im,Complex.div_ofReal_im]

#print axioms homogeneousHermitian_self_ne_zero
#print axioms homogeneousFSKernel_projectiveUnitary
#print axioms homogeneousFSKernel_add_vertical
#print axioms homogeneousFSKernel_scale
#print axioms homogeneousFSKernel_normalize
#print axioms homogeneousHermitian_pivotJetJet
#print axioms homogeneousHermitian_pivotRepJet
#print axioms homogeneousHermitian_pivotJetRep
#print axioms homogeneousHermitian_pivotRepSelf
#print axioms hw12ActualAmbientFS_finiteHermitian_im
#print axioms hw12ActualAmbientFS_same_homogeneousKernel
end CannasHarness.Ch16ProjectiveLinearHyperplane

import CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A genuine unit-normal orthonormal completion for every nonzero
linear equation on the actual homogeneous Fin → ℂ model. The ℓ² space is
used solely to obtain the basis; the returned equivalence and its exact
finite Hermitian equality are on the original chart/homogeneous model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
noncomputable section
open Set Function
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff
namespace CannasHarness.Ch16ProjectiveLinearHyperplane
open Chapter24ActualOrdinaryProjectiveAtlas

variable {m : ℕ}
local notation "V" => OrdinaryProjectiveModel
local notation "E" => fun n : ℕ => EuclideanSpace ℂ (Fin n)

/-- The actual coordinate-wise topology remains the original one. -/
def projectiveEuclideanEquiv (m : ℕ) : V m ≃L[ℂ] E m :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm

def homogeneousHermitian (z u : V m) : ℂ :=
  inner ℂ (projectiveEuclideanEquiv m z) (projectiveEuclideanEquiv m u)

theorem homogeneousHermitian_finite (z u : V m) :
    homogeneousHermitian z u = ∑ k, conj (z k) * u k := by
  change inner ℂ (WithLp.toLp 2 z : E m) (WithLp.toLp 2 u) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  apply Finset.sum_congr rfl
  intro j _
  change u j * conj (z j) = conj (z j) * u j
  exact mul_comm _ _

theorem projectiveEuclideanEquiv_single_zero (m : ℕ) :
    projectiveEuclideanEquiv (m+1) (Pi.single (0 : Fin (m+1)) (1 : ℂ)) =
      EuclideanSpace.basisFun (Fin (m+1)) ℂ 0 := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

theorem homogeneousHermitian_single_zero (x : V (m+1)) :
    homogeneousHermitian (Pi.single (0 : Fin (m+1)) (1 : ℂ)) x = x 0 := by
  rw [homogeneousHermitian_finite,Finset.sum_eq_single (0 : Fin (m+1))]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero,zero_mul]
  · simp

/-- Inner-product preservation on the literal homogeneous coordinates. -/
def PreservesHomogeneousHermitian (U : V m ≃L[ℂ] V m) : Prop :=
  ∀ x y, homogeneousHermitian (U x) (U y) = homogeneousHermitian x y

def homogeneousNormalNorm (c : V m) : ℝ := ‖projectiveEuclideanEquiv m c‖

theorem homogeneousNormalNorm_pos (c : V m) (hc : c ≠ 0) :
    0 < homogeneousNormalNorm c :=
  norm_pos_iff.mpr (fun h => hc ((projectiveEuclideanEquiv m).injective (h.trans (map_zero _).symm)))

theorem homogeneousNormalUnit_norm (c : V m) (hc : c ≠ 0) :
    ‖((↑((homogeneousNormalNorm c)⁻¹) : ℂ) • projectiveEuclideanEquiv m c)‖ = 1 := by
  have hp := homogeneousNormalNorm_pos c hc
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact inv_mul_cancel₀ hp.ne'

/-- This extends precisely the normalized given normal, in the original
first basis position, to an orthonormal basis. All coordinates are moved by
that resulting complex linear unitary, rather than postulating one. -/
theorem exists_projectiveUnitary_normal_completion (c : V (m+1)) (hc : c ≠ 0) :
    ∃ U : V (m+1) ≃L[ℂ] V (m+1),
      PreservesHomogeneousHermitian U ∧
      U (Pi.single (0 : Fin (m+1)) (1 : ℂ)) = (↑((homogeneousNormalNorm c)⁻¹) : ℂ) • c := by
  classical
  let P := projectiveEuclideanEquiv (m+1)
  let v : E (m+1) := (↑((homogeneousNormalNorm c)⁻¹) : ℂ) • P c
  let S : Set (Fin (m+1)) := {0}
  have hn : ‖v‖ = 1 := homogeneousNormalUnit_norm c hc
  letI : Subsingleton S := ⟨fun x y => Subtype.ext <|
    (mem_singleton_iff.mp x.property).trans (mem_singleton_iff.mp y.property).symm⟩
  let w : Fin (m+1) → E (m+1) := fun _ => v
  have hO : Orthonormal ℂ (S.restrict w) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hn)
  obtain ⟨b,hb⟩ := hO.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin (m+1)))
  have hb0 : b 0 = v := hb 0 (mem_singleton 0)
  let e := (EuclideanSpace.basisFun (Fin (m+1)) ℂ).equiv b (Equiv.refl (Fin (m+1)))
  let U := P.trans (e.toContinuousLinearEquiv.trans P.symm)
  have hU (x : V (m+1)) : P (U x) = e (P x) := P.apply_symm_apply _
  refine ⟨U,?_,?_⟩
  · intro x y
    change inner ℂ (P (U x)) (P (U y)) = inner ℂ (P x) (P y)
    rw [hU,hU,e.inner_map_map]
  · apply P.injective
    rw [hU, map_smul]
    change e (projectiveEuclideanEquiv (m+1) (Pi.single (0 : Fin (m+1)) (1 : ℂ))) = v
    rw [projectiveEuclideanEquiv_single_zero, OrthonormalBasis.equiv_apply_basis]
    exact hb0

theorem projectiveUnitary_normal_equation
    (c : V (m+1)) (hc : c ≠ 0) (U : V (m+1) ≃L[ℂ] V (m+1))
    (hU : PreservesHomogeneousHermitian U)
    (hu : U (Pi.single (0 : Fin (m+1)) (1 : ℂ)) = (↑((homogeneousNormalNorm c)⁻¹) : ℂ) • c)
    (z : V (m+1)) :
    homogeneousHermitian c (U z) = (↑(homogeneousNormalNorm c) : ℂ) * z 0 := by
  let r := homogeneousNormalNorm c
  have hr : r ≠ 0 := (homogeneousNormalNorm_pos c hc).ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hscale : (↑r : ℂ) • U (Pi.single (0 : Fin (m+1)) (1 : ℂ)) = c := by
    rw [hu, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hrC, one_smul]
  calc
    _ = homogeneousHermitian ((↑r : ℂ) • U (Pi.single (0 : Fin (m+1)) (1 : ℂ))) (U z) :=
      congrArg (fun q : V (m+1) => homogeneousHermitian q (U z)) hscale.symm
    _ = (↑r : ℂ) * homogeneousHermitian (U (Pi.single (0 : Fin (m+1)) (1 : ℂ))) (U z) := by
      unfold homogeneousHermitian
      rw [map_smul,inner_smul_left]
      change conj (r : ℂ) * _ = _
      rw [Complex.conj_ofReal]
    _ = _ := by rw [hU, homogeneousHermitian_single_zero]

theorem projectiveUnitary_normal_zero_iff
    (c : V (m+1)) (hc : c ≠ 0) (U : V (m+1) ≃L[ℂ] V (m+1))
    (hU : PreservesHomogeneousHermitian U)
    (hu : U (Pi.single (0 : Fin (m+1)) (1 : ℂ)) = (↑((homogeneousNormalNorm c)⁻¹) : ℂ) • c)
    (z : V (m+1)) :
    (∑ j, conj (c j) * U z j) = 0 ↔ z 0 = 0 := by
  rw [← homogeneousHermitian_finite,projectiveUnitary_normal_equation c hc U hU hu]
  simp only [mul_eq_zero, Complex.ofReal_eq_zero, (homogeneousNormalNorm_pos c hc).ne', false_or]

#print axioms homogeneousHermitian_finite
#print axioms homogeneousHermitian_single_zero
#print axioms homogeneousNormalNorm_pos
#print axioms homogeneousNormalUnit_norm
#print axioms exists_projectiveUnitary_normal_completion
#print axioms projectiveUnitary_normal_equation
#print axioms projectiveUnitary_normal_zero_iff
end CannasHarness.Ch16ProjectiveLinearHyperplane

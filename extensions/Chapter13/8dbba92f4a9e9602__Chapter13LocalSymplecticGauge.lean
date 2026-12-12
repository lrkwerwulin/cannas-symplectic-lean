import CannasHarness.Chapter13FixedPolar
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # An actual local symplectic gauge from canonical positive roots
For two skew invertible forms, id-JJ0 intertwines their orthogonal
polar complex structures. Its positive correction gives a genuine
congruence whenever that intertwiner is invertible; at the center it is
2 id, so this is precisely the required local situation. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch13LocalSymplecticGauge
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance : CompleteSpace H := FiniteDimensional.complete ℝ H

def intertwiner (W0 W : Op H) : Op H :=
  ContinuousLinearMap.id ℝ H - (polarJ W).comp (polarJ W0)
def pullPositive (W0 W : Op H) : Op H :=
  (intertwiner W0 W).adjoint.comp ((positiveFactor W).comp (intertwiner W0 W))
def gauge (W0 W : Op H) : Op H :=
  (intertwiner W0 W).comp ((root (pullPositive W0 W)).inverse.comp (root (positiveFactor W0)))

theorem positiveFactor_positive (W : Op H) (hW : SkewOp W) (hi : Function.Injective W) :
    SymmetricPositive (positiveFactor W) := root_positive _ (normalOp_positive W hW hi)

theorem positiveFactor_commutesJ (W : Op H) (hW : SkewOp W) (hi : Function.Injective W) (u : H) :
    positiveFactor W (polarJ W u) = polarJ W (positiveFactor W u) := by
  let P := positiveFactor W
  have hP := positive_isInvertible P (positiveFactor_positive W hW hi)
  have hPW : P.comp W = W.comp P := root_commutes (normalOp W) W (by
    ext z
    simp [normalOp])
  have hh := DFunLike.congr_fun hPW (P.inverse u)
  change P (W (P.inverse u)) = W (P (P.inverse u)) at hh
  rw [hP.self_apply_inverse] at hh
  exact hh.trans ((polarJ_spec W hW hi).2.2.1 u).symm

theorem polarJ_skew (W : Op H) (hW : SkewOp W) (hi : Function.Injective W) :
    SkewOp (polarJ W) := by
  intro u v
  have hh := (polarJ_spec W hW hi).2.1 u (polarJ W v)
  rw [(polarJ_spec W hW hi).1 v,inner_neg_right] at hh
  linarith

theorem intertwiner_complex (W0 W : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0)
    (hW : SkewOp W) (hi : Function.Injective W) (u : H) :
    polarJ W (intertwiner W0 W u) = intertwiner W0 W (polarJ W0 u) := by
  change polarJ W (u - polarJ W (polarJ W0 u)) =
    polarJ W0 u - polarJ W (polarJ W0 (polarJ W0 u))
  rw [map_sub,(polarJ_spec W hW hi).1,(polarJ_spec W0 h0 hi0).1,map_neg]
  abel

theorem pullPositive_pair (W0 W : Op H) (u v : H) :
    inner ℝ (pullPositive W0 W u) v =
      inner ℝ (positiveFactor W (intertwiner W0 W u)) (intertwiner W0 W v) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem pullPositive_positive (W0 W : Op H) (hW : SkewOp W) (hi : Function.Injective W)
    (hT : (intertwiner W0 W).IsInvertible) : SymmetricPositive (pullPositive W0 W) := by
  have hP := positiveFactor_positive W hW hi
  constructor
  · intro u v
    exact (pullPositive_pair W0 W u v).trans
      ((hP.1 _ _).trans
        ((real_inner_comm _ _).trans
          ((pullPositive_pair W0 W v u).symm.trans (real_inner_comm _ _))))
  · intro u hu
    rw [pullPositive_pair]
    exact hP.2 _ (fun hz => hu (hT.injective (hz.trans (map_zero _).symm)))

/-- The pulled positive factor commutes with the fixed complex structure. -/
theorem pullPositive_commutes (W0 W : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0)
    (hW : SkewOp W) (hi : Function.Injective W) :
    (pullPositive W0 W).comp (polarJ W0) = (polarJ W0).comp (pullPositive W0 W) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (pullPositive W0 W (polarJ W0 u)) v =
    inner ℝ (polarJ W0 (pullPositive W0 W u)) v
  have hL : inner ℝ (pullPositive W0 W (polarJ W0 u)) v =
      -inner ℝ (pullPositive W0 W u) (polarJ W0 v) := by
    rw [pullPositive_pair,← intertwiner_complex W0 W h0 hi0 hW hi,
      positiveFactor_commutesJ W hW hi,polarJ_skew W hW hi,
      intertwiner_complex W0 W h0 hi0 hW hi,← pullPositive_pair]
  exact hL.trans ((polarJ_skew W0 h0 hi0) _ _).symm

/-- Pulling the skew form back by the intertwiner gives J0 times the
actual positive factor Q, without any assumed symplectic gauge. -/
theorem intertwiner_pullback_pair (W0 W : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0)
    (hW : SkewOp W) (hi : Function.Injective W) (u v : H) :
    inner ℝ (W (intertwiner W0 W u)) (intertwiner W0 W v) =
      inner ℝ (polarJ W0 (pullPositive W0 W u)) v := by
  rw [← (polarJ_spec W hW hi).2.2.1 (intertwiner W0 W u),
    polarJ_skew W hW hi,intertwiner_complex W0 W h0 hi0 hW hi,
    ← pullPositive_pair,← polarJ_skew W0 h0 hi0]

/-- The canonical positive-root correction is an actual congruence of the
two original skew pairings, not merely a conjugacy of their complex structures. -/
theorem gauge_pair (W0 W : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0)
    (hW : SkewOp W) (hi : Function.Injective W)
    (hT : (intertwiner W0 W).IsInvertible) (u v : H) :
    inner ℝ (W (gauge W0 W u)) (gauge W0 W v) = inner ℝ (W0 u) v := by
  let Q := pullPositive W0 W
  let C := root Q
  let K := C.inverse
  let C0 := root (positiveFactor W0)
  have hQ := pullPositive_positive W0 W hW hi hT
  have hCpos : SymmetricPositive C := root_positive Q hQ
  have hCS (a b : H) : inner ℝ (C a) b = inner ℝ a (C b) := hCpos.1 a b
  have hC : C.IsInvertible := root_isInvertible Q hQ
  have hCK (z : H) : C (K z) = z := hC.self_apply_inverse z
  have hCsq : C.comp C = Q := root_square Q hQ
  have hC0pos : SymmetricPositive C0 := root_positive (positiveFactor W0) (positiveFactor_positive W0 h0 hi0)
  have hC0S (a b : H) : inner ℝ (C0 a) b = inner ℝ a (C0 b) := hC0pos.1 a b
  have hP0S (a b : H) : inner ℝ (positiveFactor W0 a) b = inner ℝ a (positiveFactor W0 b) :=
    (positiveFactor_positive W0 h0 hi0).1 a b
  have hC0sq : C0.comp C0 = positiveFactor W0 :=
    root_square _ (positiveFactor_positive W0 h0 hi0)
  have hCJ : C.comp (polarJ W0) = (polarJ W0).comp C :=
    root_commutes Q (polarJ W0) (pullPositive_commutes W0 W h0 hi0 hW hi)
  have hPJ0 : (positiveFactor W0).comp (polarJ W0) =
      (polarJ W0).comp (positiveFactor W0) := by
    ext z
    exact positiveFactor_commutesJ W0 h0 hi0 z
  have hC0J : C0.comp (polarJ W0) = (polarJ W0).comp C0 :=
    root_commutes _ _ hPJ0
  have hQK (z : H) : Q (K z) = C z := by
    rw [← hCsq]
    change C (C (C.inverse z)) = C z
    rw [hC.self_apply_inverse]
  have hC0Pair : inner ℝ (polarJ W0 (C0 u)) (C0 v) = inner ℝ (W0 u) v := by
    have hh := DFunLike.congr_fun hC0J u
    change C0 (polarJ W0 u) = polarJ W0 (C0 u) at hh
    rw [← hh,hC0S]
    have hs := DFunLike.congr_fun hC0sq v
    change C0 (C0 v) = positiveFactor W0 v at hs
    rw [hs,← hP0S,
      positiveFactor_commutesJ W0 h0 hi0,(polarJ_spec W0 h0 hi0).2.2.1]
  change inner ℝ (W (intertwiner W0 W (K (C0 u))))
    (intertwiner W0 W (K (C0 v))) = _
  rw [intertwiner_pullback_pair W0 W h0 hi0 hW hi,hQK]
  have hh := DFunLike.congr_fun hCJ (C0 u)
  change C (polarJ W0 (C0 u)) = polarJ W0 (C (C0 u)) at hh
  rw [← hh,hCS,hCK]
  exact hC0Pair

theorem gauge_isInvertible (W0 W : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0)
    (hW : SkewOp W) (hi : Function.Injective W)
    (hT : (intertwiner W0 W).IsInvertible) : (gauge W0 W).IsInvertible :=
  hT.comp ((root_isInvertible _ (pullPositive_positive W0 W hW hi hT)).inverse.comp
    (root_isInvertible _ (positiveFactor_positive W0 h0 hi0)))

/-- The analytic locality condition is automatic at the reference form. -/
theorem intertwiner_self (W0 : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0) :
    intertwiner W0 W0 = (2 : ℝ) • ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro u
  change u - polarJ W0 (polarJ W0 u) = (2 : ℝ) • u
  rw [(polarJ_spec W0 h0 hi0).1]
  simp only [sub_neg_eq_add,two_smul]

theorem intertwiner_self_isInvertible (W0 : Op H) (h0 : SkewOp W0) (hi0 : Function.Injective W0) :
    (intertwiner W0 W0).IsInvertible := by
  let e : H ≃L[ℝ] H := (LinearEquiv.smulOfNeZero ℝ H (2 : ℝ) (by norm_num)).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  rw [intertwiner_self W0 h0 hi0]
  apply ContinuousLinearMap.ext
  intro u
  rfl

end CannasHarness.Smooth.Ch13LocalSymplecticGauge

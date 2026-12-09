import CannasHarness.CodexAIGCUnnumbered15ProjectiveTopology
import CannasHarness.CodexAIGCUnnumbered16LocalFSKahler

/-! Homework 12 item 4, printed pp.96–97 / PDF104:b006–PDF105:b007.
The actual Fubini–Study form agrees under all homogeneous-quotient
chart changes. No global section is asserted merely from this statement. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators Manifold
open Set

namespace CannasHarness.Smooth.Ch16ProjectiveFSTransitions

open Ch15ProjectiveCharts Ch15CoordinateExtDeriv Ch15WirtingerBasis
open Ch16ProjectiveOverlap Ch16FubiniStudyOverlap Ch16HolomorphicPullback Ch16LocalFSPositivity
open Ch16LocalFSKahler

variable {n k : ℕ}
local notation "X" => Ch15Chart n

theorem projectiveTransitionDomain_isOpen (i j : Fin (n+1)) :
    IsOpen (transitionDomain i j) :=
  (affineDomain_isOpen j).preimage (fromAffine_continuous i)

/-- The squared norm of a normalized homogeneous representative is the
actual denominator of the affine Fubini–Study potential. -/
theorem normSq_homogeneousRepresentative (i : Fin (n+1)) (z : X) :
    (∑ a, ‖homogeneousRepresentative i z a‖^2) = den z := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [homogeneousRepresentative_pivot, norm_one, one_pow,
    homogeneousRepresentative_succAbove, den, EuclideanSpace.norm_sq_eq]
  ring

/-- A transition changes the literal normalized homogeneous representative
by the reciprocal of the new pivot. -/
theorem homogeneousRepresentative_transition (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    homogeneousRepresentative j (transition i j z) =
      (homogeneousRepresentative i z j)⁻¹ • homogeneousRepresentative i z := by
  funext l
  refine j.succAboveCases ?_ (fun a => ?_) l
  · rw [homogeneousRepresentative_pivot]
    change _ = (homogeneousRepresentative i z j)⁻¹ * homogeneousRepresentative i z j
    rw [inv_mul_cancel₀ ((mem_transitionDomain i j z).1 hz)]
  · rw [homogeneousRepresentative_succAbove, transition_apply]
    change _ = (homogeneousRepresentative i z j)⁻¹ *
      homogeneousRepresentative i z (j.succAbove a)
    ring

theorem den_projectiveTransition (i j : Fin (n+1)) (z : X) (hz : z ∈ transitionDomain i j) :
    den (transition i j z) = den z / ‖homogeneousRepresentative i z j‖^2 := by
  rw [← normSq_homogeneousRepresentative j (transition i j z),
    homogeneousRepresentative_transition i j z hz]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, norm_inv]
  rw [normSq_homogeneousRepresentative i z]
  ring

/-- The exact logarithmic gauge formula on every actual projective overlap. -/
theorem fsPotential_projectiveTransition (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    fsPotential (transition i j z) = fsPotential z +
      Real.log (1 / ‖homogeneousRepresentative i z j‖^2) := by
  have hd : ‖homogeneousRepresentative i z j‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr ((mem_transitionDomain i j z).1 hz))
  change Real.log (den (transition i j z)) = Real.log (den z) + _
  rw [den_projectiveTransition i j z hz, Real.log_div (den_pos z).ne' hd,
    one_div, Real.log_inv, sub_eq_add_neg]

private def pivotCopy {m : ℕ} (a : Fin (m+1)) (z : AffineChart m) : AffineChart m :=
  WithLp.toLp 2 (Fin.cons (z a) (fun _ => (0 : ℂ)))

private theorem pivotCopy_contDiff {m : ℕ} (a : Fin (m+1)) :
    ContDiff ℂ ∞ (pivotCopy a) := by
  refine (contDiff_piLp 2).2 (fun j => ?_)
  refine Fin.cases ?_ (fun k => ?_) j
  · change ContDiff ℂ ∞ (fun z : AffineChart m => z a)
    exact contDiff_piLp_apply (𝕜 := ℂ) (i := a) 2
  · change ContDiff ℂ ∞ (fun _ : AffineChart m => (0 : ℂ))
    exact contDiff_const

/-- The log gauge in an arbitrary selected affine coordinate is obtained
from the verified first-coordinate gauge by a genuine holomorphic
linear map, which need not be invertible. -/
theorem coordinateLogGauge_delDelBarWithin {m : ℕ} (a : Fin (m+1))
    (z : AffineChart m) (hz : z a ≠ 0) :
    delDelBarWithin (fun w : AffineChart m => (Real.log (1 / ‖w a‖^2) : ℂ))
      {w | w a ≠ 0} z = 0 := by
  let S : Set (AffineChart m) := {w | w a ≠ 0}
  let T := pivotCopy a
  let G : AffineChart m → ℂ := fun w => (Real.log (1 / ‖w 0‖^2) : ℂ)
  have hp : Continuous (fun w : AffineChart m => w a) :=
    (EuclideanSpace.proj (𝕜 := ℂ) a).continuous
  have hS : IsOpen S := isOpen_ne_fun hp continuous_const
  have hT : MapsTo T S (overlap m) := fun _ hw => hw
  have hden : ContDiff ℝ ∞ (fun w : AffineChart m => ‖w 0‖^2) := by
    have hL : ContDiff ℂ ∞ (fun w : AffineChart m => w 0) :=
      contDiff_piLp_apply (𝕜 := ℂ) (i := 0) 2
    exact (hL.restrict_scalars ℝ).norm_sq ℂ
  have hG : ContDiffOn ℝ ∞ G (overlap m) := by
    have hn (w : AffineChart m) (hw : w ∈ overlap m) : ‖w 0‖^2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
    have hd : ContDiffOn ℝ ∞ (fun w : AffineChart m => 1 / ‖w 0‖^2) (overlap m) :=
      contDiffOn_const.div hden.contDiffOn hn
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hd.log (fun w hw => div_ne_zero one_ne_zero (hn w hw)))
  change delDelBarWithin (G ∘ T) S z = 0
  rw [delDelBarWithin_holomorphicPullback hS (overlap_isOpen m) hz hT
    (pivotCopy_contDiff a).contDiffOn hG]
  unfold pullbackWithin
  rw [logGauge_delDelBarWithin (T z) (hT hz)]
  ext v
  simp

#print axioms normSq_homogeneousRepresentative
#print axioms homogeneousRepresentative_transition
#print axioms fsPotential_projectiveTransition
#print axioms coordinateLogGauge_delDelBarWithin


local notation "F" k => X [⋀^Fin k]→L[ℝ] ℂ

private theorem mixedComponent_add (A B : F k) (r : Fin (k+1)) :
    mixedComponent (A+B) r = mixedComponent A r + mixedComponent B r := by
  unfold mixedComponent groupedMixedWedge mixedCoefficient Ch15RealBasis.coefficient
  simp only [ContinuousAlternatingMap.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    smul_eq_mul, add_mul]

private theorem smooth_zeroForm {g : X → ℂ} {s : Set X} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (zeroForm g) s := by
  let L : ℂ →L[ℝ] F 0 :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ X ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (L ∘ g) s
  exact L.contDiff.comp_contDiffOn hg

private theorem smooth_delBarScalarWithin {g : X → ℂ} {s : Set X}
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (delBarScalarWithin g s) s := by
  have h1 : (∞ : WithTop ENat) + 1 ≤ ∞ := by rw [ENat.coe_top_add_one]
  let L : (X →L[ℝ] F 0) →L[ℝ] F 1 := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℂ
  have hd : ContDiffOn ℝ ∞ (extDerivWithin (zeroForm g) s) s := by
    change ContDiffOn ℝ ∞ (L ∘ fderivWithin ℝ (zeroForm g) s) s
    exact L.contDiff.comp_contDiffOn ((smooth_zeroForm hg).fderivWithin hs.uniqueDiffOn h1)
  unfold delBarScalarWithin exteriorComponentWithin mixedComponent groupedMixedWedge
  apply ContDiffOn.sum
  intro u _
  exact (contDiffOn_mixedCoefficient hd u).smul contDiffOn_const

/-- Linearity of the actual successive Dolbeault derivatives, exposed
for downstream affine-gauge calculations. -/
theorem delDelBarWithin_add_of_smooth {g h : X → ℂ} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) :
    delDelBarWithin (g+h) s x = delDelBarWithin g s x + delDelBarWithin h s x := by
  have hbar : EqOn (delBarScalarWithin (g+h) s)
      (delBarScalarWithin g s + delBarScalarWithin h s) s := by
    intro y hy
    have hsum : zeroForm (g+h) = zeroForm g + zeroForm h := by
      funext w
      ext v
      rfl
    change mixedComponent (extDerivWithin (zeroForm (g+h)) s y) (0 : Fin 2) = _
    rw [hsum, extDerivWithin_add (hs.uniqueDiffOn y hy)
        ((smooth_zeroForm hg).differentiableOn (by simp) y hy)
        ((smooth_zeroForm hh).differentiableOn (by simp) y hy), mixedComponent_add]
    rfl
  unfold delDelBarWithin exteriorComponentWithin
  rw [extDerivWithin_congr' hbar hx, extDerivWithin_add (hs.uniqueDiffOn x hx)]
  · exact mixedComponent_add _ _ _
  · exact (smooth_delBarScalarWithin hs hg).differentiableOn (by simp) x hx
  · exact (smooth_delBarScalarWithin hs hh).differentiableOn (by simp) x hx

private theorem extDerivWithin_open_eq (A : X → F k) {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) : extDerivWithin A s x = extDeriv A x := by
  simp only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (hs.mem_nhds hx)]

/-- Actual successive scalar derivatives only depend on the local
function around the point in the open coordinate domain. -/
theorem delDelBarWithin_local {g h : X → ℂ} {s t : Set X} {x : X}
    (hs : IsOpen s) (ht : IsOpen t) (hts : t ⊆ s) (hx : x ∈ t) (hgh : EqOn g h t) :
    delDelBarWithin g s x = delDelBarWithin h t x := by
  have hg : EqOn (delBarScalarWithin g s) (delBarScalarWithin h t) t := by
    intro y hy
    unfold delBarScalarWithin exteriorComponentWithin
    rw [extDerivWithin_open_eq _ hs (hts hy), ← extDerivWithin_open_eq _ ht hy]
    congr 1
    exact extDerivWithin_congr' (fun z hz => by simp only [zeroForm, hgh hz]) hy
  unfold delDelBarWithin exteriorComponentWithin
  rw [extDerivWithin_open_eq _ hs (hts hx), ← extDerivWithin_open_eq _ ht hx,
    extDerivWithin_congr' hg hx]

private theorem projectiveLogGauge_delDelBarWithin_of_ne (i j : Fin (n+1)) (h : i ≠ j)
    (z : X) (hz : z ∈ transitionDomain i j) :
    delDelBarWithin (fun w : X => (Real.log (1 / ‖homogeneousRepresentative i w j‖^2) : ℂ))
      (transitionDomain i j) z = 0 := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq h.symm
  subst j
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hdom : transitionDomain i (i.succAbove a) = {w : AffineChart m | w a ≠ 0} := by
      ext w
      rw [mem_transitionDomain, homogeneousRepresentative_succAbove]
      rfl
    have hz' : z ∈ {w : AffineChart m | w a ≠ 0} := by rw [← hdom]; exact hz
    simp only [homogeneousRepresentative_succAbove, hdom]
    exact coordinateLogGauge_delDelBarWithin a z hz'

private theorem fsPotential_complex_smooth :
    ContDiff ℝ ∞ (fun z : X => (fsPotential z : ℂ)) := by
  have hden : ContDiff ℝ ∞ (den (n := n)) := (contDiff_norm_sq ℂ).add contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (hden.log (fun z => (den_pos z).ne'))

/-- All actual projective chart transitions preserve the exact local
Fubini–Study form, with its unchanged i/2 normalization. -/
theorem localFSForm_projectiveTransition (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    pullbackWithin (transition i j) (transitionDomain i j) localFSForm z = localFSForm z := by
  by_cases hij : i = j
  · subst j
    have hs : transitionDomain i i = univ := by
      ext w
      simp [transitionDomain, fromAffine_mem]
    have ht : transition i i = (id : X → X) := funext (affineCoordinates_fromAffine i)
    rw [ht,hs]
    unfold pullbackWithin
    rw [fderivWithin_univ, fderiv_id]
    ext v
    rfl
  let S := transitionDomain i j
  let T := transition i j
  let P : X → ℂ := fun w => (fsPotential w : ℂ)
  let G : X → ℂ := fun w => (Real.log (1/‖homogeneousRepresentative i w j‖^2) : ℂ)
  have hs : IsOpen S := projectiveTransitionDomain_isOpen i j
  have hT : ContDiffOn ℂ ∞ T S := transition_contDiffOn i j
  have hP : ContDiff ℝ ∞ P := fsPotential_complex_smooth
  have hEq : EqOn (P ∘ T) (P+G) S := by
    intro y hy
    change (fsPotential (T y) : ℂ) =
      (fsPotential y : ℂ) + (Real.log (1/‖homogeneousRepresentative i y j‖^2) : ℂ)
    exact_mod_cast fsPotential_projectiveTransition i j y hy
  have hG : ContDiffOn ℝ ∞ G S := by
    apply ((hP.comp_contDiffOn (hT.restrict_scalars ℝ)).sub hP.contDiffOn).congr
    intro y hy
    change G y = P (T y) - P y
    have h := hEq hy
    change P (T y) = P y + G y at h
    rw [h, add_sub_cancel_left]
  have hPB := delDelBarWithin_holomorphicPullback hs isOpen_univ hz
    (mapsTo_univ T S) hT hP.contDiffOn
  have hid : delDelBarWithin (P ∘ T) S z = delDelBarWithin P univ z := by
    calc
      _ = delDelBarWithin (P+G) S z := delDelBarWithin_local hs hs (fun _ h => h) hz hEq
      _ = delDelBarWithin P S z + delDelBarWithin G S z :=
        delDelBarWithin_add_of_smooth hs hz hP.contDiffOn hG
      _ = delDelBarWithin P univ z := by
        rw [show delDelBarWithin G S z = 0 from
          projectiveLogGauge_delDelBarWithin_of_ne i j hij z hz, add_zero]
        exact (delDelBarWithin_local isOpen_univ hs (subset_univ S) hz (fun _ _ => rfl)).symm
  have h := hPB.symm.trans hid
  change (((Complex.I / 2) • delDelBarWithin P univ (T z)).compContinuousLinearMap
    (fderivWithin ℝ T S z)) = (Complex.I / 2) • delDelBarWithin P univ z
  exact congrArg (fun A : F 2 => (Complex.I / 2) • A) h

/-- The overlap identity for the actual real form from V45. This is a
compatibility equality on all overlaps and does not by itself build a section. -/
theorem localFSRealForm_projectiveTransition (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    (localFSRealForm (transition i j z)).compContinuousLinearMap
      (fderivWithin ℝ (transition i j) (transitionDomain i j) z) = localFSRealForm z := by
  have h := localFSForm_projectiveTransition i j z hz
  exact congrArg (fun A : F 2 => Complex.reCLM.compContinuousAlternatingMap A) h

#print axioms delDelBarWithin_add_of_smooth
#print axioms delDelBarWithin_local
#print axioms localFSForm_projectiveTransition
#print axioms localFSRealForm_projectiveTransition

end CannasHarness.Smooth.Ch16ProjectiveFSTransitions

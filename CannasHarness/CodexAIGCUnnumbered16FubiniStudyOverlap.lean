import CannasHarness.CodexAIGCUnnumbered16HolomorphicPullback
import CannasHarness.CodexAIGCUnnumbered16LogGauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Homework 12 item 3, PDF104:b005. Actual vanishing of the logarithmic
gauge's mixed derivative and the actual Fubini–Study overlap identity. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate BigOperators
open Set

namespace CannasHarness.Smooth.Ch16FubiniStudyOverlap

open Ch15CoordinateExtDeriv Ch15WirtingerBasis Ch16HolomorphicPullback
open Ch16ProjectiveOverlap

variable {n k : ℕ}

local notation "X" => Ch15Chart n
local notation "F" k => X [⋀^Fin k]→L[ℝ] ℂ

/-- Interpret scalar functions as literal alternating zero-forms. -/
def zeroForm (g : X → ℂ) (x : X) : F 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ X (Fin 0) (g x)

/-- The (0,1) derivative of a scalar function on a coordinate domain. -/
def delBarScalarWithin (g : X → ℂ) (s : Set X) (x : X) : F 1 :=
  exteriorComponentWithin (zeroForm g) s x (0 : Fin 2)

/-- The (1,1) derivative of the actual (0,1) derivative of a scalar. -/
def delDelBarWithin (g : X → ℂ) (s : Set X) (x : X) : F 2 :=
  exteriorComponentWithin (delBarScalarWithin g s) s x (1 : Fin 3)

private theorem mixedComponent_add' (A B : F k) (r : Fin (k+1)) :
    mixedComponent (A+B) r = mixedComponent A r + mixedComponent B r := by
  unfold mixedComponent groupedMixedWedge mixedCoefficient Ch15RealBasis.coefficient
  simp only [ContinuousAlternatingMap.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    smul_eq_mul, add_mul]

private theorem mixedComponent_zero' (r : Fin (k+1)) :
    mixedComponent (0 : F k) r = 0 := by
  unfold mixedComponent groupedMixedWedge mixedCoefficient Ch15RealBasis.coefficient
  apply Finset.sum_eq_zero
  intro u _
  ext v
  simp [ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private theorem extDerivWithin_open_eq (A : X → F k) {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) : extDerivWithin A s x = extDeriv A x := by
  simp only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (hs.mem_nhds hx)]

private theorem smooth_zeroForm {g : X → ℂ} {s : Set X} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (zeroForm g) s := by
  let L : ℂ →L[ℝ] F 0 :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ X ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (L ∘ g) s
  exact L.contDiff.comp_contDiffOn hg

private theorem smooth_exteriorComponentWithin {A : X → F k} {s : Set X}
    (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s) (r : Fin (k+2)) :
    ContDiffOn ℝ ∞ (fun x => exteriorComponentWithin A s x r) s := by
  have h1 : (∞ : WithTop ENat) + 1 ≤ ∞ := by rw [ENat.coe_top_add_one]
  let L : (X →L[ℝ] F k) →L[ℝ] F (k+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℂ
  have hd : ContDiffOn ℝ ∞ (extDerivWithin A s) s := by
    change ContDiffOn ℝ ∞ (L ∘ fderivWithin ℝ A s) s
    exact L.contDiff.comp_contDiffOn (hA.fderivWithin hs.uniqueDiffOn h1)
  unfold exteriorComponentWithin mixedComponent groupedMixedWedge
  apply ContDiffOn.sum
  intro u _
  exact (contDiffOn_mixedCoefficient hd u).smul contDiffOn_const

private theorem delBarScalarWithin_add {g h : X → ℂ} {s : Set X}
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) :
    EqOn (delBarScalarWithin (g+h) s)
      (delBarScalarWithin g s + delBarScalarWithin h s) s := by
  intro x hx
  have hsum : zeroForm (g+h) = zeroForm g + zeroForm h := by
    funext y
    ext v
    rfl
  change mixedComponent (extDerivWithin (zeroForm (g+h)) s x) (0 : Fin 2) = _
  rw [hsum, extDerivWithin_add (hs.uniqueDiffOn x hx)
      ((smooth_zeroForm hg).differentiableOn (by simp) x hx)
      ((smooth_zeroForm hh).differentiableOn (by simp) x hx), mixedComponent_add']
  rfl

private theorem delDelBarWithin_add {g h : X → ℂ} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) :
    delDelBarWithin (g+h) s x = delDelBarWithin g s x + delDelBarWithin h s x := by
  unfold delDelBarWithin exteriorComponentWithin
  rw [extDerivWithin_congr' (delBarScalarWithin_add hs hg hh) hx,
    extDerivWithin_add (hs.uniqueDiffOn x hx)]
  · exact mixedComponent_add' _ _ _
  · exact (smooth_exteriorComponentWithin hs (smooth_zeroForm hg) _).differentiableOn (by simp) x hx
  · exact (smooth_exteriorComponentWithin hs (smooth_zeroForm hh) _).differentiableOn (by simp) x hx

private theorem delDelBarWithin_congr_open {g h : X → ℂ} {s t : Set X} {x : X}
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

private theorem typeOneForm (L : X →L[ℝ] ℂ) (p q : ℕ) (hpq : p+q=1)
    (hL : ∀ v, L (Ch15Wirtinger.mulI v) = Complex.I * ((p : ℂ) - (q : ℂ)) * L v) :
    PointwiseBidegree Ch15Wirtinger.mulI p q
      (ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) L) := by
  refine ⟨hpq, fun v => ?_⟩
  rw [slotAction, Fin.sum_univ_one]
  change L (Function.update v 0 (Ch15Wirtinger.mulI (v 0)) 0) = _
  rw [Function.update_self]
  exact hL (v 0)

private theorem holo_zeroForm_extDeriv_type {g : X → ℂ} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hg : ContDiffOn ℂ ∞ g s) :
    PointwiseBidegree Ch15Wirtinger.mulI 1 0 (extDerivWithin (zeroForm g) s x) := by
  unfold zeroForm
  rw [extDerivWithin_constOfIsEmpty g (hs.uniqueDiffOn x hx)]
  refine typeOneForm _ 1 0 rfl fun v => ?_
  have hg' := (hg.differentiableOn (by simp)) x hx
  rw [← hg'.restrictScalars_fderivWithin ℝ (hs.uniqueDiffOn x hx)]
  change fderivWithin ℂ g s x (Complex.I • v) = _
  simp [map_smul, smul_eq_mul]

private theorem anti_zeroForm_extDeriv_type {g : X → ℂ} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hg : ContDiffOn ℂ ∞ g s) :
    PointwiseBidegree Ch15Wirtinger.mulI 0 1
      (extDerivWithin (zeroForm (fun y => conj (g y))) s x) := by
  unfold zeroForm
  rw [extDerivWithin_constOfIsEmpty _ (hs.uniqueDiffOn x hx)]
  refine typeOneForm _ 0 1 rfl fun v => ?_
  have hg' := (hg.differentiableOn (by simp)) x hx
  let D := (fderivWithin ℂ g s x).restrictScalars ℝ
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h : HasFDerivWithinAt (fun y => conj (g y)) (c.comp D) s x :=
    c.hasFDerivAt.comp_hasFDerivWithinAt x (hg'.hasFDerivWithinAt.restrictScalars ℝ)
  rw [h.fderivWithin (hs.uniqueDiffOn x hx)]
  change conj (fderivWithin ℂ g s x (Complex.I • v)) = _
  simp [map_smul, smul_eq_mul, Complex.conj_I, c, D]

/-- A holomorphic plus its conjugate scalar potential has zero literal
(1,1) derivative; on the conjugate branch `delBar` is the whole
exterior derivative, so this is the local, actual square-zero theorem. -/
theorem delDelBarWithin_holomorphic_add_conj {g : X → ℂ} {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hg : ContDiffOn ℂ ∞ g s) :
    delDelBarWithin (fun y => g y + conj (g y)) s x = 0 := by
  let h : X → ℂ := fun y => conj (g y)
  have hgR : ContDiffOn ℝ ∞ g s := hg.restrict_scalars ℝ
  have hh : ContDiffOn ℝ ∞ h s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hgR
  have hbar : EqOn (delBarScalarWithin (g+h) s) (extDerivWithin (zeroForm h) s) s := by
    intro y hy
    rw [delBarScalarWithin_add hs hgR hh hy]
    change mixedComponent (extDerivWithin (zeroForm g) s y) (0 : Fin 2) +
      mixedComponent (extDerivWithin (zeroForm h) s y) (0 : Fin 2) = _
    rw [mixedComponent_eq_ite_of_bidegree (1 : Fin 2) (holo_zeroForm_extDeriv_type hs hy hg),
      mixedComponent_eq_ite_of_bidegree (0 : Fin 2) (anti_zeroForm_extDeriv_type hs hy hg)]
    simp [h]
  change mixedComponent (extDerivWithin (delBarScalarWithin (g+h) s) s x) (1 : Fin 3) = 0
  rw [extDerivWithin_congr' hbar hx,
    extDerivWithin_extDerivWithin_apply ((smooth_zeroForm hh).contDiffWithinAt hx)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hs.uniqueDiffOn (subset_closure (hs.interior_eq.symm ▸ hx)) hx, mixedComponent_zero']

/-- The actual (1,1) derivative of the textbook logarithmic gauge vanishes
throughout the specified overlap, not just away from a fixed branch cut. -/
theorem logGauge_delDelBarWithin {m : ℕ} (p : AffineChart m) (hp : p ∈ overlap m) :
    delDelBarWithin (fun z : AffineChart m => (Real.log (1 / ‖z 0‖^2) : ℂ)) (overlap m) p = 0 := by
  obtain ⟨U, hU, hpU, hUsub, g, hg, hgauge⟩ := logGauge_locally_holomorphic_add_conj p hp
  rw [delDelBarWithin_congr_open (overlap_isOpen m) hU hUsub hpU hgauge]
  exact delDelBarWithin_holomorphic_add_conj hU hpU hg

#print axioms delDelBarWithin_holomorphic_add_conj
#print axioms logGauge_delDelBarWithin


/-- The two successive actual projected derivatives of a smooth scalar
commute with holomorphic pullback on open coordinate domains. -/
theorem delDelBarWithin_holomorphicPullback {g : X → ℂ} {T : X → X} {s t : Set X} {x : X}
    (hs : IsOpen s) (ht : IsOpen t) (hx : x ∈ s) (hT : MapsTo T s t)
    (hTC : ContDiffOn ℂ ∞ T s) (hg : ContDiffOn ℝ ∞ g t) :
    delDelBarWithin (g ∘ T) s x =
      pullbackWithin T s (delDelBarWithin g t) x := by
  have hz : zeroForm (g ∘ T) = pullbackWithin T s (zeroForm g) := by
    funext y
    ext v
    rfl
  have hb : EqOn (delBarScalarWithin (g ∘ T) s) (pullbackWithin T s (delBarScalarWithin g t)) s := by
    intro y hy
    unfold delBarScalarWithin
    rw [hz]
    exact exteriorComponentWithin_holomorphicPullback hs hy hT hTC (zeroForm g)
      ((smooth_zeroForm hg).differentiableOn (by simp) _ (hT hy)) (0 : Fin 2)
  have hd : DifferentiableWithinAt ℝ (delBarScalarWithin g t) t (T x) :=
    (smooth_exteriorComponentWithin ht (smooth_zeroForm hg) (0 : Fin 2)).differentiableOn
      (by simp) _ (hT hx)
  unfold delDelBarWithin
  have he := exteriorComponentWithin_holomorphicPullback hs hx hT hTC
    (delBarScalarWithin g t) hd (1 : Fin 3)
  unfold exteriorComponentWithin at he ⊢
  rw [extDerivWithin_congr' hb hx]
  exact he

/-- The book's actual local complex-valued Fubini–Study (1,1)-form,
with its stated normalization. No positivity or real Kähler claim is
built into this definition. -/
def localFSForm (x : X) : F 2 :=
  (Complex.I / 2) • delDelBarWithin (fun y : X => (fsPotential y : ℂ)) univ x

private theorem fsPotential_complex_smooth :
    ContDiff ℝ ∞ (fun y : X => (fsPotential y : ℂ)) := by
  have hsq : ContDiff ℝ ∞ (fun y : X => ‖y‖^2) := contDiff_norm_sq ℂ
  have hlog : ContDiff ℝ ∞ (fun y : X => fsPotential y) :=
    (hsq.add contDiff_const).log (fun y => show ‖y‖^2+1 ≠ 0 by positivity)
  exact Complex.ofRealCLM.contDiff.comp hlog

/-- On the actual overlap, the reciprocal chart transition pulls the
actual local Fubini–Study form back to itself. -/
theorem localFSForm_reciprocalOverlap {m : ℕ} (x : AffineChart m) (hx : x ∈ overlap m) :
    pullbackWithin reciprocalTransition (overlap m) localFSForm x = localFSForm x := by
  let s := overlap m
  let T := reciprocalTransition (n := m)
  let P : AffineChart m → ℂ := fun z => (fsPotential z : ℂ)
  let G : AffineChart m → ℂ := fun z => (Real.log (1/‖z 0‖^2) : ℂ)
  have hs : IsOpen s := overlap_isOpen m
  have hT : ContDiffOn ℂ ∞ T s := reciprocalTransition_contDiffOn
  have hP : ContDiff ℝ ∞ P := fsPotential_complex_smooth
  have hEq : EqOn (P ∘ T) (P+G) s := by
    intro y hy
    change (fsPotential (T y) : ℂ) = (fsPotential y : ℂ) + (Real.log (1/‖y 0‖^2) : ℂ)
    exact_mod_cast fsPotential_reciprocalTransition y hy
  have hG : ContDiffOn ℝ ∞ G s := by
    apply ((hP.comp_contDiffOn (hT.restrict_scalars ℝ)).sub hP.contDiffOn).congr
    intro y hy
    change G y = P (T y) - P y
    have h := hEq hy
    change P (T y) = P y + G y at h
    rw [h, add_sub_cancel_left]
  have hPB := delDelBarWithin_holomorphicPullback hs isOpen_univ hx
    (mapsTo_univ T s) hT hP.contDiffOn
  have hid : delDelBarWithin (P ∘ T) s x = delDelBarWithin P univ x := by
    calc
      _ = delDelBarWithin (P+G) s x :=
        delDelBarWithin_congr_open hs hs (fun _ h => h) hx hEq
      _ = delDelBarWithin P s x + delDelBarWithin G s x :=
        delDelBarWithin_add hs hx hP.contDiffOn hG
      _ = delDelBarWithin P univ x := by
        rw [show delDelBarWithin G s x = 0 from logGauge_delDelBarWithin x hx, add_zero]
        exact (delDelBarWithin_congr_open isOpen_univ hs (subset_univ s) hx
          (fun _ _ => rfl)).symm
  have h := hPB.symm.trans hid
  change (((Complex.I / 2) • delDelBarWithin P univ (T x)).compContinuousLinearMap
    (fderivWithin ℝ T s x)) = (Complex.I / 2) • delDelBarWithin P univ x
  have h' := congrArg (fun A : AffineChart m [⋀^Fin 2]→L[ℝ] ℂ => (Complex.I / 2) • A) h
  exact h'

#print axioms delDelBarWithin_holomorphicPullback
#print axioms localFSForm_reciprocalOverlap

end CannasHarness.Smooth.Ch16FubiniStudyOverlap

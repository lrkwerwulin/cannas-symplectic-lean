import CannasHarness.CodexAIGCChapter18HamiltonGradient
import CannasHarness.CodexAIGCChapter22AbelianMoment

/-! Cannas da Silva §22.4 PDF145:b006–008: the position translation
action of R³ on canonical R⁶ and its full dual-valued linear momentum. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch22LinearMomentum
open Ch18Gradient Ch22AbelianMoment
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "G" => Multiplicative (Coordinates 3)
local notation "I" => 𝓘(ℝ,P)
local notation "J" => 𝓘(ℝ,V)

local instance : ChartedSpace V G := inferInstanceAs (ChartedSpace V V)
local instance : IsManifold J ∞ G := inferInstanceAs (IsManifold J ∞ V)

/-- Actual position translations; the multiplicative type synonym encodes
the additive group of the same real Euclidean model. -/
def positionTranslation : SmoothAction V G P P where
  action a p := (p.1 + a.toAdd, p.2)
  one p := by change (p.1 + 0, p.2) = p; simp
  mul a b p := by
    change (p.1 + (a.toAdd + b.toAdd), p.2) = (p.1 + b.toAdd + a.toAdd, p.2)
    rw [add_comm a.toAdd, ← add_assoc]
  smooth := by
    have h : ContDiff ℝ ∞ (fun ap : V × P ↦ (ap.2.1 + ap.1, ap.2.2)) := by fun_prop
    rw [← modelWithCornersSelf_prod]
    have hh : ContMDiff 𝓘(ℝ,V × P) I ∞ (fun ap : V × P ↦ (ap.2.1 + ap.1, ap.2.2)) := h.contMDiff
    convert hh using 1 <;> try rfl
    exact heq_of_eq (chartedSpaceSelf_prod (H := V) (H' := P))

private def positionLin : V →L[ℝ] P :=
  (ContinuousLinearMap.id ℝ V).prod 0

/-- The actual generator of each Lie-algebra element translates positions only. -/
theorem position_fundamental (a : TangentSpace J (1 : G)) (p : P) :
    (positionTranslation.fundamental a p : P) = (a, 0) := by
  change mfderiv J I (fun b : V ↦ (p.1 + b,p.2)) 0 a = _
  rw [mfderiv_eq_fderiv]
  have h : HasFDerivAt (fun b : V ↦ (p.1 + b,p.2)) positionLin 0 := by
    have he : (fun b : V ↦ (p.1 + b,p.2)) = (fun b : V ↦ p + positionLin b) := by
      funext b
      change (p.1 + b,p.2) = (p.1 + b,p.2 + 0)
      rw [add_zero]
    rw [he]
    exact positionLin.hasFDerivAt.const_add p
  rw [h.fderiv]
  rfl

/-- Euclidean metric dual of the actual second coordinate. -/
def linearMomentum : P → V →L[ℝ] ℝ := fun p ↦ innerSL ℝ p.2

theorem linearMomentum_component (a : V) (p : P) :
    linearMomentum p a = ∑ i : Fin 3, p.2 i * a i := by
  simp [linearMomentum, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

theorem linearMomentum_isMomentMap :
    IsMomentMap positionTranslation (canonicalEuclideanSymplectic 3) linearMomentum := by
  apply isMomentMap_iff_invariant.mpr
  refine ⟨?_, ?_, ?_⟩
  · let L : P →L[ℝ] (V →L[ℝ] ℝ) := (innerSL ℝ).comp (ContinuousLinearMap.snd ℝ V V)
    exact L.contDiff.contMDiff
  · intro a p v
    let a' : V := a
    let L : P →L[ℝ] ℝ := (innerSL ℝ a').comp (ContinuousLinearMap.snd ℝ V V)
    have he : (fun q : P ↦ linearMomentum q a) = L := by
      funext q
      change innerSL ℝ q.2 a' = innerSL ℝ a' q.2
      exact real_inner_comm a' q.2
    change mfderiv I 𝓘(ℝ,ℝ) (fun q : P ↦ linearMomentum q a) p v =
      Form.eval₂ (canonicalEuclideanForm 3) p (positionTranslation.fundamental a p) v
    erw [he, mfderiv_eq_fderiv, L.fderiv, position_fundamental, canonicalEuclideanForm_eval]
    have h := linearMomentum_component (a : V) v
    change L v = standardFormValue ((a : V), 0) v
    simp only [standardFormValue, PiLp.zero_apply, mul_zero, sub_zero]
    rw [show L v = linearMomentum v (a : V) from (congrFun he v).symm, h]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · intro g p
    rfl

theorem positionTranslation_isSymplectic :
    positionTranslation.IsSymplectic (canonicalEuclideanSymplectic 3) := by
  intro g
  funext p
  let L : P →L[ℝ] P := ContinuousLinearMap.id ℝ P
  have he : positionTranslation.action g = (fun q : P ↦ (g.toAdd, (0 : V)) + L q) := by
    funext q
    change (q.1 + g.toAdd, q.2) = (g.toAdd + q.1, 0 + q.2)
    rw [zero_add, add_comm q.1]
  have hder : (mfderiv I I (positionTranslation.action g) p : P →L[ℝ] P) = L := by
    rw [mfderiv_eq_fderiv, he]
    exact (L.hasFDerivAt.const_add (g.toAdd, (0 : V))).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  let A : P [⋀^Fin 2]→L[ℝ] ℝ := canonicalEuclideanForm 3 p
  change A ((show P →L[ℝ] P from mfderiv I I (positionTranslation.action g) p) ∘ v) = A v
  exact congrArg (fun D : P →L[ℝ] P ↦ A (D ∘ v)) hder

theorem positionTranslation_isHamiltonian :
    positionTranslation.IsHamiltonian (canonicalEuclideanSymplectic 3) :=
  ⟨positionTranslation_isSymplectic, linearMomentum, linearMomentum_isMomentMap⟩

#print axioms positionTranslation_isSymplectic
#print axioms positionTranslation_isHamiltonian

#print axioms positionTranslation
#print axioms position_fundamental
#print axioms linearMomentum_component
#print axioms linearMomentum_isMomentMap
end CannasHarness.Smooth.Ch22LinearMomentum

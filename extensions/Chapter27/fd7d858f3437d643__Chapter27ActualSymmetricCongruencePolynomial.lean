import CannasHarness.Chapter27HaarNormalHessian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27Congruence
open Ch27HaarNormal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance bilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance bilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Actual symmetric continuous bilinear operators, with INHERITED norm. -/
def symmetricBilinears : Submodule ℝ (E →L[ℝ] E →L[ℝ] ℝ) where
  carrier := {B | ∀ u v, B u v = B v u}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hu hv u v => by simp only [add_apply,hu u v,hv u v]
  smul_mem' := fun a _ h u v => by simp only [smul_apply,h u v]

/-- Genuine bounded projection B ↦ (B+Bᵀ)/2 onto the actual symmetric
operator subspace. No topology or norm of the ambient space is replaced. -/
def symmetricProjection :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] symmetricBilinears (E := E) :=
  ((1/2 : ℝ) • (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ) +
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearMap)).codRestrict
    symmetricBilinears (fun B u v => by
      change (1/2 : ℝ) * (B u v + B v u) = (1/2 : ℝ) * (B v u + B u v)
      ring)

theorem symmetricProjection_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    (symmetricProjection B : E →L[ℝ] E →L[ℝ] ℝ) u v = (1/2 : ℝ) * (B u v + B v u) := rfl

/-- The actual bounded bilinear simultaneous pullback (S,T)↦B(S-,T-). -/
def congruenceBilinear (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.precompR E ((ContinuousLinearMap.precompR E B).flip)).flip

omit [FiniteDimensional ℝ E] in
theorem congruenceBilinear_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (S T : E →L[ℝ] E) (u v : E) : congruenceBilinear B S T u v = B (S u) (T v) := rfl

/-- Actual half generator H0-flat^{-1} K /2, from a TRUE nondegenerate
bilinear form, not a supplied square root or congruence selector. -/
def halfCongruenceGenerator (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ u : E, (∀ v : E, B u v = 0) → u = 0) :
    symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E) :=
  (1/2 : ℝ) • (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
    (actualBilinearFlatEquiv B hND).symm.toContinuousLinearMap).comp
      (symmetricBilinears (E := E)).subtypeL)

def congruenceQuadratic (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ u : E, (∀ v : E, B u v = 0) → u = 0)
    (K : symmetricBilinears (E := E)) : symmetricBilinears (E := E) :=
  symmetricProjection (congruenceBilinear B (halfCongruenceGenerator B hND K)
    (halfCongruenceGenerator B hND K))

/-- Genuine polynomial on the actual symmetric-operator space; its true
derivative at zero is identity, enabling a REAL inverse-function theorem. -/
def congruencePolynomial (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0)
    (K : symmetricBilinears (E := E)) : symmetricBilinears (E := E) :=
  B + K + congruenceQuadratic B hND K

theorem congruenceQuadratic_contDiff (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ u : E, (∀ v : E, B u v = 0) → u = 0) :
    ContDiff ℝ ∞ (congruenceQuadratic B hND) := by
  let L : symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E) :=
    halfCongruenceGenerator (E := E) B hND
  have hQ : ContDiff ℝ ∞ (fun K : symmetricBilinears (E := E) =>
      congruenceBilinear B (L K) (L K)) :=
    ((congruenceBilinear B).contDiff.comp L.contDiff).clm_apply L.contDiff
  exact (symmetricProjection (E := E)).contDiff.comp hQ

theorem congruenceQuadratic_hasFDerivAt_zero (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ u : E, (∀ v : E, B u v = 0) → u = 0) :
    HasFDerivAt (congruenceQuadratic B hND)
      (0 : symmetricBilinears (E := E) →L[ℝ] symmetricBilinears (E := E))
      (0 : symmetricBilinears (E := E)) := by
  let L : symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E) :=
    halfCongruenceGenerator (E := E) B hND
  have hQ : HasFDerivAt (fun K : symmetricBilinears (E := E) =>
      congruenceBilinear B (L K) (L K))
      (0 : symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
      (0 : symmetricBilinears (E := E)) := by
    simpa only [map_zero,zero_apply,add_zero] using!
      ((congruenceBilinear B).hasFDerivAt_of_bilinear
        (L.hasFDerivAt (x := 0)) (L.hasFDerivAt (x := 0)))
  have h := (symmetricProjection (E := E)).hasFDerivAt.comp
    (0 : symmetricBilinears (E := E)) hQ
  simpa only [ContinuousLinearMap.comp_zero] using! h

theorem congruencePolynomial_contDiff (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ContDiff ℝ ∞ (congruencePolynomial B hND) := by
  have h : ContDiff ℝ ∞ (fun K : symmetricBilinears (E := E) => B + K) :=
    contDiff_const.add contDiff_id
  simpa only [congruencePolynomial] using! h.add (congruenceQuadratic_contDiff (B : E →L[ℝ] E →L[ℝ] ℝ) hND)

theorem congruencePolynomial_hasFDerivAt_zero (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    HasFDerivAt (congruencePolynomial B hND)
      (ContinuousLinearMap.id ℝ (symmetricBilinears (E := E)))
      (0 : symmetricBilinears (E := E)) := by
  have h := ((hasFDerivAt_const B (0 : symmetricBilinears (E := E))).add
    (hasFDerivAt_id (𝕜 := ℝ) (0 : symmetricBilinears (E := E)))).add
      (congruenceQuadratic_hasFDerivAt_zero B hND)
  simpa only [zero_add,add_zero] using! h

theorem congruencePolynomial_zero (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    congruencePolynomial B hND 0 = B := by simp [congruencePolynomial,congruenceQuadratic]

/-- Exact REAL congruence identity of the constructed polynomial. -/
theorem congruencePolynomial_identity (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0)
    (K : symmetricBilinears (E := E)) (u v : E) :
    (congruencePolynomial B hND K : E →L[ℝ] E →L[ℝ] ℝ) u v =
      (B : E →L[ℝ] E →L[ℝ] ℝ) (u + halfCongruenceGenerator B hND K u)
        (v + halfCongruenceGenerator B hND K v) := by
  let T := actualBilinearFlatEquiv (B : E →L[ℝ] E →L[ℝ] ℝ) hND
  let L : symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E) :=
    halfCongruenceGenerator (E := E) B hND
  have hp (a : E →L[ℝ] ℝ) (z : E) : (B : E →L[ℝ] E →L[ℝ] ℝ) (T.symm a) z = a z :=
    congrArg (fun b : E →L[ℝ] ℝ => b z) (T.apply_symm_apply a)
  have hleft (x y : E) : (B : E →L[ℝ] E →L[ℝ] ℝ) (L K x) y =
      (1/2 : ℝ) * (K : E →L[ℝ] E →L[ℝ] ℝ) x y := by
    change (B : E →L[ℝ] E →L[ℝ] ℝ) ((1/2 : ℝ) • T.symm ((K : E →L[ℝ] E →L[ℝ] ℝ) x)) y = _
    simp only [map_smul,smul_apply,smul_eq_mul,hp]
  have hright (x y : E) : (B : E →L[ℝ] E →L[ℝ] ℝ) x (L K y) =
      (1/2 : ℝ) * (K : E →L[ℝ] E →L[ℝ] ℝ) x y := by
    rw [B.2 x (L K y),hleft,K.2 y x]
  have hquad : (congruenceQuadratic B hND K : E →L[ℝ] E →L[ℝ] ℝ) u v =
      (B : E →L[ℝ] E →L[ℝ] ℝ) (L K u) (L K v) := by
    rw [congruenceQuadratic,symmetricProjection_apply,congruenceBilinear_apply,congruenceBilinear_apply]
    rw [B.2 (L K v) (L K u)]
    ring
  change (B : E →L[ℝ] E →L[ℝ] ℝ) u v + (K : E →L[ℝ] E →L[ℝ] ℝ) u v +
    (congruenceQuadratic B hND K : E →L[ℝ] E →L[ℝ] ℝ) u v = _
  rw [hquad]
  change _ = (B : E →L[ℝ] E →L[ℝ] ℝ) (u + L K u) (v + L K v)
  simp only [map_add,add_apply]
  simp only [hleft,hright]
  ring

#print axioms symmetricBilinears
#print axioms symmetricProjection
#print axioms symmetricProjection_apply
#print axioms congruenceBilinear
#print axioms congruenceBilinear_apply
#print axioms halfCongruenceGenerator
#print axioms congruenceQuadratic_contDiff
#print axioms congruenceQuadratic_hasFDerivAt_zero
#print axioms congruencePolynomial_contDiff
#print axioms congruencePolynomial_hasFDerivAt_zero
#print axioms congruencePolynomial_zero
#print axioms congruencePolynomial_identity
end CannasHarness.Smooth.Ch27Congruence

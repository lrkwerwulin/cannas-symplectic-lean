import CannasHarness.Chapter06RiemannianCoordinateKoszul
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Orthogonal splitting for the actual varying positive metric, with
the original algebraic quotient and a smooth projection operator.
No Euclidean metric or chosen varying complement is supplied. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def covectorRestrict (D : F →L[ℝ] E) : Covector E →L[ℝ] Covector F :=
  (ContinuousLinearMap.compL ℝ F E ℝ).flip D

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def tangentMetricAdjoint (D : F →L[ℝ] E) (g : Gram E) : E →L[ℝ] Covector F :=
  (covectorRestrict D).comp g

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def inducedTangentGram (D : F →L[ℝ] E) (g : Gram E) : Gram F :=
  (tangentMetricAdjoint D g).comp D

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma tangentMetricAdjoint_apply (D : F →L[ℝ] E) (g : Gram E) (v : E) (u : F) :
    tangentMetricAdjoint D g v u = g v (D u) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma inducedTangentGram_apply (D : F →L[ℝ] E) (g : Gram E) (v u : F) :
    inducedTangentGram D g v u = g (D v) (D u) := rfl

omit [FiniteDimensional ℝ E] in
theorem inducedTangentGram_isInvertible (D : F →L[ℝ] E) (g : Gram E) (hD : Injective D)
    (hSym : ∀ v w, g v w = g w v) (hPos : ∀ v ≠ 0, 0 < g v v) :
    (inducedTangentGram D g).IsInvertible := by
  let f : F → Gram F := fun _ => inducedTangentGram D g
  have hf : IsSmoothChartMetric (univ : Set F) f := by
    refine ⟨isOpen_univ,contDiffOn_const,?_,?_⟩
    · intro _ _ v w
      exact hSym (D v) (D w)
    · intro _ _ v hv
      exact hPos (D v) (fun h => hv (hD (h.trans (map_zero D).symm)))
  exact chartGram_isInvertible hf (x := 0) (mem_univ _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The residual is the genuine metric normal projection, not a
projection along a preassigned normal complement. -/
def metricNormalResidual (D : F →L[ℝ] E) (g : Gram E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    D.comp ((inducedTangentGram D g).inverse.comp (tangentMetricAdjoint D g))

variable {D : F →L[ℝ] E} {g : Gram E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormalResidual_orthogonal
    (h : (inducedTangentGram D g).IsInvertible) (v : E) (u : F) :
    g (metricNormalResidual D g v) (D u) = 0 := by
  let P := tangentMetricAdjoint D g
  let K := inducedTangentGram D g
  have he := congrArg (fun L : Covector F →L[ℝ] Covector F => L (P v)) h.self_comp_inverse
  change P (D (K.inverse (P v))) = P v at he
  have hN : P (metricNormalResidual D g v) = 0 := by
    change P (v - D (K.inverse (P v))) = 0
    rw [map_sub,he,sub_self]
  exact congrArg (fun a : Covector F => a u) hN

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormalResidual_kills_tangent
    (h : (inducedTangentGram D g).IsInvertible) (u : F) :
    metricNormalResidual D g (D u) = 0 := by
  let K := inducedTangentGram D g
  have hk := congrArg (fun L : F →L[ℝ] F => L u) h.inverse_comp_self
  change K.inverse (K u) = u at hk
  change D u - D (K.inverse (K u)) = 0
  rw [hk,sub_self]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormalResidual_same_quotient (v : E) :
    (Submodule.Quotient.mk (metricNormalResidual D g v) : E ⧸ D.toLinearMap.range) =
      Submodule.Quotient.mk v := by
  apply (Submodule.Quotient.eq (D.toLinearMap.range)).2
  refine ⟨-(inducedTangentGram D g).inverse (tangentMetricAdjoint D g v),?_⟩
  change D (-(inducedTangentGram D g).inverse (tangentMetricAdjoint D g v)) =
    v - D ((inducedTangentGram D g).inverse (tangentMetricAdjoint D g v)) - v
  rw [map_neg]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormalResidual_fixed_of_orthogonal {v : E} (hv : ∀ u, g v (D u) = 0) :
    metricNormalResidual D g v = v := by
  have he : tangentMetricAdjoint D g v = 0 := ContinuousLinearMap.ext hv
  change v - D ((inducedTangentGram D g).inverse (tangentMetricAdjoint D g v)) = v
  rw [he,map_zero,map_zero,sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def metricNormalQuotientLift (D : F →L[ℝ] E) (g : Gram E)
    (h : (inducedTangentGram D g).IsInvertible) :
    (E ⧸ D.toLinearMap.range) →ₗ[ℝ] E :=
  D.toLinearMap.range.liftQ (metricNormalResidual D g).toLinearMap
    (by rintro _ ⟨u,rfl⟩; exact metricNormalResidual_kills_tangent h u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormal_unique_representative (h : (inducedTangentGram D g).IsInvertible) (q : E ⧸ D.toLinearMap.range) :
    ∃! v : E, (∀ u, g v (D u) = 0) ∧ (Submodule.Quotient.mk v : E ⧸ D.toLinearMap.range) = q := by
  obtain ⟨w,rfl⟩ := (Submodule.Quotient.mk_surjective (p := D.toLinearMap.range)) q
  refine ⟨metricNormalResidual D g w,⟨metricNormalResidual_orthogonal h w,
    metricNormalResidual_same_quotient w⟩,?_⟩
  intro v hv
  have he := congrArg (metricNormalQuotientLift D g h) hv.2
  change metricNormalResidual D g v = metricNormalResidual D g w at he
  rwa [metricNormalResidual_fixed_of_orthogonal hv.1] at he

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the actual normal projection follows from
invertibility of the positive induced tangent Gram matrix. -/
theorem metricNormalResidual_smooth {S : Set Z} {d : Z → F →L[ℝ] E} {b : Z → Gram E}
    (hd : ContDiffOn ℝ ∞ d S) (hb : ContDiffOn ℝ ∞ b S)
    (hI : ∀ z ∈ S, (inducedTangentGram (d z) (b z)).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z => metricNormalResidual (d z) (b z)) S := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let W : (F →L[ℝ] E) →L[ℝ] (Covector E →L[ℝ] Covector F) :=
    (ContinuousLinearMap.compL ℝ F E ℝ).flip
  have hW : ContDiffOn ℝ ∞ (fun z => covectorRestrict (d z)) S := W.contDiff.comp_contDiffOn hd
  have hP : ContDiffOn ℝ ∞ (fun z => tangentMetricAdjoint (d z) (b z)) S := hW.clm_comp hb
  have hK : ContDiffOn ℝ ∞ (fun z => inducedTangentGram (d z) (b z)) S := hP.clm_comp hd
  have hInv : ContDiffOn ℝ ∞ (fun z => (inducedTangentGram (d z) (b z)).inverse) S := by
    intro z hz
    exact (hI z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (hK z hz)
  exact contDiffOn_const.sub (hd.clm_comp (hInv.clm_comp hP))

#print axioms inducedTangentGram_isInvertible
#print axioms metricNormalResidual_orthogonal
#print axioms metricNormal_unique_representative
#print axioms metricNormalResidual_smooth
end CannasHarness.Smooth.Ch06RiemannianCoordinates

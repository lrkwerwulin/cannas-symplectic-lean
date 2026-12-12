import CannasHarness.Chapter06RiemannianMetricNormalLinear
import Mathlib.Analysis.Normed.Group.Quotient

/-! The addition derivative in the genuine tangent plus metric-normal
directions is invertible. This is the exact linear input for the
inverse function theorem of the normal shooting map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def metricNormalQuotientLiftL (D : F →L[ℝ] E) (g : Gram E)
    (h : (inducedTangentGram D g).IsInvertible) : (E ⧸ D.toLinearMap.range) →L[ℝ] E :=
  D.toLinearMap.range.liftQL (metricNormalResidual D g)
    (by rintro _ ⟨u,rfl⟩; exact metricNormalResidual_kills_tangent h u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricNormalQuotientLiftL_rightInverse (D : F →L[ℝ] E) (g : Gram E)
    (h : (inducedTangentGram D g).IsInvertible) :
    RightInverse (metricNormalQuotientLiftL D g h) D.toLinearMap.range.mkQL := by
  intro q
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective D.toLinearMap.range q
  exact metricNormalResidual_same_quotient v

/-- The actual chart's fixed quotient coordinates and the real metric
normal representative give a continuous linear isomorphism under
addition with the true tangent image. -/
def metricTangentNormalSumEquiv (D : F →L[ℝ] E) (hD : Injective D) (g : Gram E)
    (h : (inducedTangentGram D g).IsInvertible)
    (c : (E ⧸ D.toLinearMap.range) ≃L[ℝ] Q) : (F × Q) ≃L[ℝ] E := by
  let π := D.toLinearMap.range.mkQL
  let N := (metricNormalQuotientLiftL D g h).comp c.symm.toContinuousLinearMap
  let A : F × Q →L[ℝ] E := D.coprod N
  have hπN (v : Q) : π (N v) = c.symm v := metricNormalQuotientLiftL_rightInverse D g h (c.symm v)
  have hπD (u : F) : π (D u) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨u,rfl⟩
  have hAi : Injective A := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    change D u + N v = D u' + N v' at he
    have hq := congrArg π he
    rw [map_add,map_add,hπD,hπD,zero_add,zero_add,hπN,hπN] at hq
    have hv : v = v' := c.symm.injective hq
    refine Prod.ext (hD ?_) hv
    exact add_right_cancel (by simpa only [hv] using he)
  have hAs : Surjective A := by
    intro y
    let v := c (π y)
    have hq : π (N v) = π y := (hπN v).trans (c.symm_apply_apply (π y))
    have hD' : y - N v ∈ D.toLinearMap.range := by
      apply (Submodule.Quotient.mk_eq_zero _).1
      change π (y-N v) = 0
      rw [map_sub,hq,sub_self]
    obtain ⟨u,hu⟩ := hD'
    exact ⟨(u,v),by change D.toLinearMap u + N v = y; rw [hu,sub_add_cancel]⟩
  letI : FiniteDimensional ℝ Q :=
    LinearEquiv.finiteDimensional c.toLinearEquiv
  exact (LinearEquiv.ofBijective A.toLinearMap ⟨hAi,hAs⟩).toContinuousLinearEquiv

theorem metricTangentNormalSumEquiv_apply (D : F →L[ℝ] E) (hD : Injective D) (g : Gram E)
    (h : (inducedTangentGram D g).IsInvertible)
    (c : (E ⧸ D.toLinearMap.range) ≃L[ℝ] Q) (u : F) (v : Q) :
    metricTangentNormalSumEquiv D hD g h c (u,v) =
      D u + metricNormalQuotientLiftL D g h (c.symm v) := rfl

#print axioms metricNormalQuotientLiftL_rightInverse
#print axioms metricTangentNormalSumEquiv_apply
end CannasHarness.Smooth.Ch06RiemannianCoordinates

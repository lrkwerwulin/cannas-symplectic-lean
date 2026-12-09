import CannasHarness.CodexAIGCUnnumbered29TorusTangent
import CannasHarness.CodexAIGCUnnumbered29GlobalHamiltonianBridge

/-! Continuous-dual-valued actual descended moment, in the period-one convention. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Delzant
variable {n d : ℕ}

private def ch29InverseTangentCLM (n : ℕ) : ch29TorusModel n →L[ℝ] (Fin n → ℝ) :=
  let L := (ch29PeriodOneTangentEquiv n).symm.toLinearMap
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Pair a real moment point continuously with the actual torus tangent. -/
def ch29PeriodOneMomentDual (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (ch29TorusModel n →L[ℝ] ℝ) :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) i).comp (ch29InverseTangentCLM n))

theorem ch29PeriodOneMomentDual_apply (p : Fin n → ℝ) (X : ch29TorusModel n) :
    ch29PeriodOneMomentDual n p X = ∑ i, p i * (ch29PeriodOneTangentEquiv n).symm X i := by
  simp [ch29PeriodOneMomentDual, ch29InverseTangentCLM, smul_eq_mul]

/-- The literal descended moment with values in the continuous dual of
the actual identity tangent. -/
def ch29OrbitQuotientDualMoment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (ch28RealProjection v)) :
    ch29KernelOrbitQuotient v bounds → (ch29TorusModel n →L[ℝ] ℝ) :=
  ch29PeriodOneMomentDual n ∘ ch29OrbitQuotientMoment v bounds hs

theorem ch29OrbitQuotientDualMoment_contMDiff
    {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    letI := ch29VertexChartedSpace hD hF
    ContMDiff 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,ch29TorusModel n →L[ℝ] ℝ) ∞
      (ch29OrbitQuotientDualMoment v bounds hs) := by
  letI := ch29VertexChartedSpace hD hF
  exact (ch29PeriodOneMomentDual n).contDiff.contMDiff.comp
    (ch29OrbitQuotientMoment_contMDiff hD hF hs)

/-- Since the torus is abelian, its coadjoint equivariance is exactly
invariance; the dual-valued moment is constant along the actual orbits. -/
theorem ch29OrbitQuotientDualMoment_invariant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) (t : Fin n → Circle)
    (q : ch29KernelOrbitQuotient v bounds) :
    ch29OrbitQuotientDualMoment v bounds hs (ch29ResidualOnClasses v bounds ht t q) =
      ch29OrbitQuotientDualMoment v bounds hs q := by
  have he := (ch29OrbitQuotientMoment_eq_iff_residualOrbit v bounds hs ht q
    (ch29ResidualOnClasses v bounds ht t q)).2 ⟨t,rfl⟩
  exact congrArg (ch29PeriodOneMomentDual n) he.symm

/-- Conjugation on the actual product-circle manifold has identity tangent
derivative; hence the invariance above is exactly coadjoint equivariance. -/
theorem ch29Torus_conj_mfderiv (n : ℕ) (a : Fin n → Circle) :
    letI := ch29TorusChartedSpace n
    mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,ch29TorusModel n)
      (fun t : Fin n → Circle ↦ a * t * a⁻¹) 1 =
      ContinuousLinearMap.id ℝ (ch29TorusModel n) := by
  letI := ch29TorusChartedSpace n
  have he : (fun t : Fin n → Circle ↦ a * t * a⁻¹) = id := by
    funext t
    simp [mul_comm a t, mul_assoc]
  rw [he]
  exact mfderiv_id

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29OrbitQuotientDualMoment_contMDiff
#print axioms CannasHarness.Delzant.ch29OrbitQuotientDualMoment_invariant

#print axioms CannasHarness.Delzant.ch29Torus_conj_mfderiv

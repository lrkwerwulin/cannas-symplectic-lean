import CannasHarness.CodexAIGCChapter27MomentComponentCriticalLocus

set_option autoImplicit false
noncomputable section
open Set Filter ChartedSpace Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27IntegralMomentPullback

open Ch27IntegerTorus Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup

/-- Real tangent map of a finite integer matrix in ordinary coordinates. -/
def matrixCLM {n m : ℕ} (A : Fin m → Fin n → ℤ) : TorusVector n →L[ℝ] TorusVector m :=
  ContinuousLinearMap.pi fun j ↦ ∑ i, (A j i : ℝ) • ContinuousLinearMap.proj i

theorem matrixCLM_apply {n m : ℕ} (A : Fin m → Fin n → ℤ) (x : TorusVector n) :
    matrixCLM A x = matrixReal A x := by
  funext j
  simp only [matrixCLM, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, matrixReal]

/-- The actual quotient torus homomorphism, not a substitute on the cover. -/
def matrixGroupHom {n m : ℕ} (A : Fin m → Fin n → ℤ) : PeriodOneGroup n →* PeriodOneGroup m :=
  (matrixTorusHom A).toMultiplicative

theorem matrixGroupHom_continuous {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Continuous (matrixGroupHom A) := matrixTorusHom_continuous A

theorem matrixGroupHom_surjective {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (hA : Surjective (matrixCLM A)) : Surjective (matrixGroupHom A) := by
  intro g
  obtain ⟨y,hy⟩ := (quotientCoordinates_isOpenQuotientMap m).surjective g.toAdd
  obtain ⟨x,hx⟩ := hA y
  refine ⟨Multiplicative.ofAdd (quotientCoordinates x), ?_⟩
  change matrixTorusHom A (quotientCoordinates x) = g.toAdd
  rw [matrixTorusHom_quotientCoordinates, ← matrixCLM_apply, hx, hy]

theorem matrixGroupHom_chart {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (g : PeriodOneGroup n) (x : TorusVector n) :
    matrixGroupHom A (torusTranslatedQuotient g x) =
      torusTranslatedQuotient (matrixGroupHom A g) (matrixCLM A x) := by
  rw [torusTranslatedQuotient_apply, map_mul, torusTranslatedQuotient_apply]
  congr 1
  change matrixTorusHom A (quotientCoordinates x) = quotientCoordinates (matrixCLM A x)
  rw [matrixTorusHom_quotientCoordinates, matrixCLM_apply]

private theorem translated_source_zero {n : ℕ} (g : PeriodOneGroup n) :
    (0 : TorusVector n) ∈ (torusTranslatedQuotient g).source := by
  rw [torusTranslatedQuotient_source]
  exact zero_mem_centeredQuotient_source n

private theorem translated_chart_center {n : ℕ} (g : PeriodOneGroup n) :
    (torusTranslatedQuotient g).symm g = 0 := by
  have h := (torusTranslatedQuotient g).left_inv (translated_source_zero g)
  rwa [torusTranslatedQuotient_zero] at h

theorem matrixGroupHom_chart_eventuallyEq {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (g : PeriodOneGroup n) :
    (fun x ↦ (torusTranslatedQuotient (matrixGroupHom A g)).symm
      (matrixGroupHom A (torusTranslatedQuotient g x))) =ᶠ[𝓝 (0 : TorusVector n)]
      matrixCLM A := by
  let Q := torusTranslatedQuotient (matrixGroupHom A g)
  have hn : Q.source ∈ 𝓝 (matrixCLM A (0 : TorusVector n)) := by
    rw [map_zero]
    exact Q.open_source.mem_nhds (translated_source_zero _)
  filter_upwards [(matrixCLM A).continuous.continuousAt.preimage_mem_nhds hn] with x hx
  change Q.symm (matrixGroupHom A (torusTranslatedQuotient g x)) = _
  rw [matrixGroupHom_chart]
  exact Q.left_inv hx

theorem matrixGroupHom_contMDiff {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    ContMDiff 𝓘(ℝ,TorusVector n) 𝓘(ℝ,TorusVector m) ∞ (matrixGroupHom A) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  intro g
  refine contMDiffAt_iff.mpr ⟨(matrixGroupHom_continuous A).continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞ (fun x ↦ (torusTranslatedQuotient (matrixGroupHom A g)).symm
    (matrixGroupHom A (torusTranslatedQuotient g x))) (range 𝓘(ℝ,TorusVector n))
    ((torusTranslatedQuotient g).symm g)
  rw [translated_chart_center]
  exact ((matrixCLM A).contDiff.contDiffAt.congr_of_eventuallyEq
    (matrixGroupHom_chart_eventuallyEq A g)).contDiffWithinAt

theorem matrixGroupHom_hasMFDerivAt {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (g : PeriodOneGroup n) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    HasMFDerivAt 𝓘(ℝ,TorusVector n) 𝓘(ℝ,TorusVector m)
      (matrixGroupHom A) g (matrixCLM A) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  refine ⟨(matrixGroupHom_continuous A).continuousAt,?_⟩
  change HasFDerivWithinAt (fun x ↦ (torusTranslatedQuotient (matrixGroupHom A g)).symm
    (matrixGroupHom A (torusTranslatedQuotient g x))) (matrixCLM A)
    (range 𝓘(ℝ,TorusVector n)) ((torusTranslatedQuotient g).symm g)
  rw [translated_chart_center]
  exact ((matrixCLM A).hasFDerivAt.congr_of_eventuallyEq
    (matrixGroupHom_chart_eventuallyEq A g)).hasFDerivWithinAt

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Precomposition of the genuine smooth action with the integer torus map. -/
def pullbackAction {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    SmoothAction (TorusVector m) (PeriodOneGroup m) E M →
      SmoothAction (TorusVector n) (PeriodOneGroup n) E M := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  intro ψ
  refine ⟨fun g p ↦ ψ.action (matrixGroupHom A g) p, ?_, ?_, ?_⟩
  · intro p
    rw [map_one, ψ.one]
  · intro g h p
    rw [map_mul, ψ.mul]
  · exact ψ.smooth.comp (((matrixGroupHom_contMDiff A).comp contMDiff_fst).prodMk contMDiff_snd)

theorem pullbackAction_isSymplectic {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    ∀ (ψ : SmoothAction (TorusVector m) (PeriodOneGroup m) E M) (w : SymplecticForm E M),
      ψ.IsSymplectic w → (pullbackAction A ψ).IsSymplectic w := by
  intro ψ w h g
  exact h (matrixGroupHom A g)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullbackAction_fundamental {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    letI := periodOneTorus_lieGroup n
    letI := periodOneTorus_lieGroup m
    ∀ (ψ : SmoothAction (TorusVector m) (PeriodOneGroup m) E M) (p : M) (X : TorusVector n),
      (pullbackAction A ψ).fundamental X p = ψ.fundamental (matrixCLM A X) p := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  letI := periodOneTorus_lieGroup n
  letI := periodOneTorus_lieGroup m
  intro ψ p X
  let o := fun g : PeriodOneGroup m ↦ ψ.action g p
  have ho : ContMDiff 𝓘(ℝ,TorusVector m) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc := HasMFDerivAt.comp (1 : PeriodOneGroup n)
    ((ho.mdifferentiableAt (by simp)).hasMFDerivAt)
    (matrixGroupHom_hasMFDerivAt A (1 : PeriodOneGroup n))
  change mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) (o ∘ matrixGroupHom A) 1 X =
    mfderiv 𝓘(ℝ,TorusVector m) 𝓘(ℝ,E) o 1 (matrixCLM A X)
  rw [hc.mfderiv]
  change mfderiv 𝓘(ℝ,TorusVector m) 𝓘(ℝ,E) o (matrixGroupHom A 1) (matrixCLM A X) =
    mfderiv 𝓘(ℝ,TorusVector m) 𝓘(ℝ,E) o 1 (matrixCLM A X)
  rw [map_one]

/-- Pull a genuine moment covector back along the actual derivative. -/
def pullbackCovector {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    (TorusVector m →L[ℝ] ℝ) →L[ℝ] (TorusVector n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (TorusVector n) (TorusVector m) ℝ).flip (matrixCLM A)

private theorem torus_adjoint_eq {n : ℕ} :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (g : PeriodOneGroup n) (X : TorusVector n), adjointAtOne (D := TorusVector n) g X = X := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro g X
  have h : (fun t : PeriodOneGroup n ↦ g * t * g⁻¹) = id := by
    funext t
    change g * t * g⁻¹ = t
    rw [mul_comm g t, mul_assoc, mul_inv_cancel, mul_one]
  unfold adjointAtOne
  rw [h, mfderiv_id]
  rfl

theorem pullbackAction_isMomentMap {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    letI := periodOneTorus_lieGroup n
    letI := periodOneTorus_lieGroup m
    ∀ (ψ : SmoothAction (TorusVector m) (PeriodOneGroup m) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector m →L[ℝ] ℝ), IsMomentMap ψ w μ →
      IsMomentMap (pullbackAction A ψ) w (pullbackCovector A ∘ μ) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  letI := periodOneTorus_lieGroup n
  letI := periodOneTorus_lieGroup m
  intro ψ w μ hm
  refine ⟨(pullbackCovector A).contDiff.contMDiff.comp hm.smooth, ?_, ?_⟩
  · intro X p v
    rw [pullbackAction_fundamental]
    exact hm.hamiltonian (matrixCLM A X) p v
  · intro g p X
    rw [torus_adjoint_eq]
    have h := hm.equivariant (matrixGroupHom A g) p (matrixCLM A X)
    rw [torus_adjoint_eq] at h
    exact h

end CannasHarness.Smooth.Ch27IntegralMomentPullback

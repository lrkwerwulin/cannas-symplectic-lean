import CannasHarness.IntegralPivot
import CannasHarness.NativeRegularValueDensity

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27MomentDualCoordinate
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27IntegralMomentPullback Ch27IntegralPivot Ch27NativeRegularValueDensity

/-- The ordinary coordinate tuple is genuinely equivalent to the continuous dual. -/
def dualCoordinateEquiv (n : ℕ) : (TorusVector n →L[ℝ] ℝ) ≃L[ℝ] TorusVector n := by
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] TorusVector n :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  let R : TorusVector n → (TorusVector n →L[ℝ] ℝ) :=
    fun y ↦ ∑ i, y i • (ContinuousLinearMap.proj i : TorusVector n →L[ℝ] ℝ)
  have hL : ∀ η, L η = dualCoords η := fun _ ↦ rfl
  have hr : RightInverse R L := by
    intro y
    rw [hL]
    funext i
    change (∑ j, y j • (ContinuousLinearMap.proj j : TorusVector n →L[ℝ] ℝ)) (Pi.single i 1) = y i
    simp [sum_apply, Pi.single_apply, mul_ite]
  have hl : LeftInverse R L := by
    intro η
    rw [hL]
    ext x
    change (∑ j, dualCoords η j • (ContinuousLinearMap.proj j : TorusVector n →L[ℝ] ℝ)) x = η x
    have he : (∑ i, x i • (Pi.single i (1 : ℝ) : TorusVector n)) = x := by
      calc
        _ = ∑ i, Pi.single i (x i) := by
          apply Finset.sum_congr rfl
          intro i _
          funext k
          by_cases h : k = i <;> simp [h]
        _ = x := Finset.univ_sum_single x
    conv_rhs => rw [← he, map_sum]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, map_smul,
      smul_eq_mul, dualCoords]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hl.injective, hr.surjective⟩).toContinuousLinearEquiv

theorem dualCoordinateEquiv_apply (n : ℕ) (η : TorusVector n →L[ℝ] ℝ) :
    dualCoordinateEquiv n η = dualCoords η := rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Regular values remain dense in the coordinate tuple of the actual
moment map. The proof transports the true manifold derivatives. -/
theorem actualMomentMap_dense_regularCoordinateValues [CompactSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ → ψ.IsSymplectic w →
      let F : M → TorusVector n := dualCoords ∘ μ
      Dense {y : TorusVector n | ∀ p : M, F p = y →
        Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n) F p : E →L[ℝ] TorusVector n)} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ F
  let e := dualCoordinateEquiv n
  let W := TorusVector n →L[ℝ] ℝ
  have h := actualMomentMap_dense_regularValues n ψ w μ hm hψ
  have he : IsOpenMap e.symm := e.symm.toHomeomorph.isOpenMap
  refine (h.preimage he).mono ?_
  intro y hy p hp
  have hp' : μ p = e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hp
  have hr := hy p hp'
  have hd := mfderiv_comp p
    ((e.toContinuousLinearMap.contDiff.contMDiff : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,TorusVector n)
      ∞ e).mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, e.toContinuousLinearMap.fderiv] at hd
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n) F p : E →L[ℝ] TorusVector n) =
    e.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p) at hd
  rw [hd]
  exact e.surjective.comp hr

end CannasHarness.Smooth.Ch27MomentDualCoordinate

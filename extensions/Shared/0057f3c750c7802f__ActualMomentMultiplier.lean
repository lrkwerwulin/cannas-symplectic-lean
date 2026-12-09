import CannasHarness.ActualFlatMomentRank
import CannasHarness.PartialLevelActualChart

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27ActualMomentMultiplier

open Ch27MomentComponentChartHessian
open CannasHarness.Chapter27PartialLevelActualChart

variable {D G E M I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [Fintype I]

private theorem finite_coordinates (l : (I → ℝ) →L[ℝ] ℝ) :
    ∃ a : I → ℝ, ∀ z : I → ℝ, l z = ∑ i, a i * z i := by
  classical
  let b := Pi.basisFun ℝ I
  refine ⟨fun i ↦ l (b i), fun z ↦ ?_⟩
  calc
    l z = l (∑ i, b.repr z i • b i) := congrArg l (b.sum_repr z).symm
    _ = ∑ i, l (b i) * z i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl

/-- A constrained critical component at a regular partial moment level
admits an actual Lie-algebra correction. Its height on that level
is unchanged after subtracting the value at the center. -/
theorem actual_moment_multiplier (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
    (X : D) (Y : I → D) (p : M)
    (L : E →L[ℝ] (I → ℝ))
    (hL : HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p))
    (hs : Surjective L)
    (hc : ∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0) :
    ∃ a : I → ℝ,
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ)
        (fun q : M ↦ μ q (X - ∑ i, a i • Y i)) p) = 0 ∧
      ∀ q : M, (∀ i, μ q (Y i) = μ p (Y i)) →
        μ q (X - ∑ i, a i • Y i) - μ p (X - ∑ i, a i • Y i) =
          μ q X - μ p X := by
  classical
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : e p ∈ e.target := e.map_source hp
  have hsm (Z : D) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M ↦ μ q Z) :=
    (ContinuousLinearMap.apply ℝ ℝ Z).contDiff.contMDiff.comp hm.smooth
  have hdif : DifferentiableAt ℝ (componentInChart μ X p) (e p) := by
    have h : ContDiffOn ℝ ∞ (componentInChart μ X p) e.target :=
      ((hsm X).comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
    exact ((h _ hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨B, hB⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hBr : RightInverse B L := fun z ↦ congrArg (fun A : (I → ℝ) →L[ℝ] (I → ℝ) ↦ A z) hB
  obtain ⟨l, hder⟩ := corrected_height_has_zero_derivative
    (fun y i ↦ componentInChart μ (Y i) p y)
    (componentInChart μ X p) (e p) L B hBr _ hL hdif.hasFDerivAt hc
  obtain ⟨a, ha⟩ := finite_coordinates l
  let Z : D := X - ∑ i, a i • Y i
  have hlin (q : M) : μ q Z = μ q X - l (fun i ↦ μ q (Y i)) := by
    dsimp [Z]
    rw [map_sub, map_sum, ha]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have heq : (fun y ↦ componentInChart μ X p y -
      l (fun i ↦ componentInChart μ (Y i) p y)) = componentInChart μ Z p :=
    funext fun y ↦ (hlin (e.symm y)).symm
  rw [heq] at hder
  have hfc := hder.fderiv
  let F : M → ℝ := fun q ↦ μ q Z
  have he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have hP : e.symm (e p) = p := e.left_inv hp
  have hFa : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) F (e.symm (e p)) :=
    (hsm Z).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (e p) hFa (he.mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at hcomp
  change fderiv ℝ (componentInChart μ Z p) (e p) =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) F (e.symm (e p))).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p)) at hcomp
  rw [hfc, hP] at hcomp
  have hsym := he.symm_comp_deriv hp
  refine ⟨a, ?_, fun q hq ↦ ?_⟩
  · let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) F p
    let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p)
    let P : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
    change C.comp P = ContinuousLinearMap.id ℝ E at hsym
    change (0 : E →L[ℝ] ℝ) = A.comp C at hcomp
    change A = 0
    ext v
    have hh := congrArg (fun T : E →L[ℝ] ℝ ↦ T (P v)) hcomp
    change 0 = A (C (P v)) at hh
    have hv := congrArg (fun T : E →L[ℝ] E ↦ T v) hsym
    change C (P v) = v at hv
    rw [hv] at hh
    exact hh.symm
  · change μ q Z - μ p Z = _
    rw [hlin q, hlin p, show (fun i ↦ μ q (Y i)) = (fun i ↦ μ p (Y i)) from funext hq]
    ring

end CannasHarness.Smooth.Ch27ActualMomentMultiplier

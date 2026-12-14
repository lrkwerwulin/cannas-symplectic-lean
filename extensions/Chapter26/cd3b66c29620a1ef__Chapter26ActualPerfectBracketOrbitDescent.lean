import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The unique canonical covector descending an orbit cocycle along a
perfect bracket, with continuous linear dependence on the whole cocycle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "Bilin" => (D →L[ℝ] D →L[ℝ] ℝ)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "PairCoeffs" => ((D × D) →₀ ℝ)

def ch26ActualBracketTotal (br : D × D → D) : PairCoeffs →ₗ[ℝ] D :=
  Finsupp.linearCombination ℝ br

theorem ch26_actual_bracket_total_range (br : D × D → D) :
    LinearMap.range (ch26ActualBracketTotal br) = Submodule.span ℝ (range br) :=
  Finsupp.range_linearCombination ℝ

private def ch26BilinearEvaluate (u v : D) : Bilin →ₗ[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (D →L[ℝ] ℝ) u)).toLinearMap

theorem ch26_dual_extensional_on_perfect_bracket {br : D × D → D}
    (hgen : Submodule.span ℝ (range br) = ⊤) {μ ν : Dual}
    (h : ∀ u v : D, μ (br (u,v)) = ν (br (u,v))) : μ = ν := by
  have hR : LinearMap.range (ch26ActualBracketTotal br) = ⊤ :=
    (ch26_actual_bracket_total_range br).trans hgen
  have hs := LinearMap.range_eq_top.mp hR
  ext x
  obtain ⟨l,hl⟩ := hs x
  rw [← hl]
  change μ.toLinearMap (Finsupp.linearCombination ℝ br l) =
    ν.toLinearMap (Finsupp.linearCombination ℝ br l)
  rw [Finsupp.apply_linearCombination,Finsupp.apply_linearCombination]
  have hEq : μ.toLinearMap ∘ br = ν.toLinearMap ∘ br := by
    funext y
    exact h y.1 y.2
  rw [hEq]

variable [FiniteDimensional ℝ D]

private def ch26RawNormalizeLinear (s : D →ₗ[ℝ] PairCoeffs) :
    Bilin →ₗ[ℝ] Dual :=
  let F : PairCoeffs →ₗ[ℝ] Bilin →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ (fun y : D × D => ch26BilinearEvaluate y.1 y.2)
  let G : Bilin →ₗ[ℝ] D →ₗ[ℝ] ℝ := (F.comp s).flip
  (LinearMap.toContinuousLinearMap : (D →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Dual).toLinearMap.comp G

/-- Even though constructing a section of the generating bracket uses
a choice, on actual descended alternating data the covector is unique.
Its dependence on the input lives in one continuous linear map. -/
theorem ch26_perfect_bracket_admits_orbit_cocycle_normalizer {br : D × D → D}
    (hgen : Submodule.span ℝ (range br) = ⊤) :
    ∃ N : Bilin →L[ℝ] Dual, ∀ (K : Bilin) (μ : Dual),
      (∀ u v : D, K u v = μ (br (u,v))) → N K = μ := by
  have hR : LinearMap.range (ch26ActualBracketTotal br) = ⊤ :=
    (ch26_actual_bracket_total_range br).trans hgen
  obtain ⟨s,hs⟩ := (ch26ActualBracketTotal br).exists_rightInverse_of_surjective hR
  let L : Bilin →ₗ[ℝ] Dual := ch26RawNormalizeLinear s
  letI : FiniteDimensional ℝ Dual := ContinuousLinearMap.finiteDimensional
  letI : FiniteDimensional ℝ Bilin := ContinuousLinearMap.finiteDimensional
  have hL : Continuous (L : Bilin → Dual) :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Bilin) (F' := Dual) L
  refine ⟨⟨L, hL⟩,?_⟩
  intro K μ h
  ext x
  change (Finsupp.linearCombination ℝ
    (fun y : D × D => ch26BilinearEvaluate y.1 y.2) (s x)) K = μ x
  let ev : (Bilin →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ := LinearMap.applyₗ (R := ℝ) K
  change ev (Finsupp.linearCombination ℝ
    (fun y : D × D => ch26BilinearEvaluate y.1 y.2) (s x)) = μ x
  rw [Finsupp.apply_linearCombination]
  have hK : ev ∘ (fun y : D × D => ch26BilinearEvaluate y.1 y.2) = μ.toLinearMap ∘ br := by
    funext y
    exact h y.1 y.2
  rw [hK,← Finsupp.apply_linearCombination]
  exact congrArg μ (LinearMap.congr_fun hs x)

section SmoothFamily
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Abstract descent of actually smooth orbit data. Each individual
covector may a priori exist merely pointwise; the normalized family is
smooth, and preserves the exact factorization at every point. -/
theorem ch26_smooth_orbit_descent_of_pointwise_exactness
    {br : D × D → D} (hgen : Submodule.span ℝ (range br) = ⊤)
    (C : M → Bilin) (hC : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Bilin) ∞ C)
    (hex : ∀ p : M, ∃ μ : Dual, ∀ u v : D, C p u v = μ (br (u,v))) :
    ∃ μ : M → Dual, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Dual) ∞ μ ∧
      ∀ (p : M) (u v : D), μ p (br (u,v)) = C p u v := by
  obtain ⟨N,hN⟩ := ch26_perfect_bracket_admits_orbit_cocycle_normalizer hgen
  refine ⟨N ∘ C, N.contMDiff.comp hC, ?_⟩
  intro p u v
  obtain ⟨ν,hν⟩ := hex p
  change N (C p) (br (u,v)) = C p u v
  rw [hN (C p) ν hν]
  exact (hν u v).symm
end SmoothFamily

#print axioms ch26_dual_extensional_on_perfect_bracket
#print axioms ch26_perfect_bracket_admits_orbit_cocycle_normalizer
#print axioms ch26_smooth_orbit_descent_of_pointwise_exactness
end CannasHarness.Smooth.Ch26OrbitDescent

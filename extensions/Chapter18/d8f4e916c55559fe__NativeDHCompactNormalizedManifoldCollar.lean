import Mathlib.Analysis.Normed.Module.Basic
import NativeDHTranslationFlowCollar
import NativeDHMomentTranslationBootstrap
import CannasHarness.CannasSix.Ch18.RawSmoothManifoldFlowGerm

/-! Cannas da Silva, Lemma 30.6: the genuine smooth ambient normal flow
and saturated topological collar from a compactly supported smooth
transverse field normalized on a moment band. Uses the exact B/D
manifold flow providers. Construction of the normalized invariant
field and the relative symplectic correction are independent. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
open Set ContinuousLinearMap
open scoped Manifold ContDiff
open CannasHarness.Smooth (SmoothVectorField Isotopy)
open CannasHarness.Smooth.Ch06CompactFlowUniformization
open NativeDHTranslationFlowCollar NativeDHMomentTranslationBootstrap
namespace NativeDHCompactNormalizedManifoldCollar

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem moment_hasDerivAlongIntegral (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (V : (x : M) → TangentSpace IE x) (γ : ℝ → M)
    (hγ : IsMIntegralCurve (I := IE) γ V) (t : ℝ) :
    HasDerivAt (fun u ↦ μ (γ u)) (mfderiv IE IR μ (γ t) (V (γ t))) t := by
  have hma : ContMDiffAt IE IR ∞ μ (γ t) := hμ.contMDiffAt
  have hd : HasMFDerivAt IE IR μ (γ t) (mfderiv IE IR μ (γ t)) :=
    (hma.mdifferentiableAt (by simp)).hasMFDerivAt
  let D : E →L[ℝ] ℝ := mfderiv IE IR μ (γ t)
  let T : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t))
  have h : HasFDerivAt (fun u ↦ μ (γ u)) (D.comp T) t :=
    (hd.comp t (hγ t)).hasFDerivAt
  have hOne : (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) = (1 : ℝ) := rfl
  have he : (D.comp T) 1 = D (show E from V (γ t)) := by
    change D (((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t))) 1) = D (show E from V (γ t))
    rw [ContinuousLinearMap.smulRight_apply,hOne,one_smul]
  exact h.hasDerivAt.congr_deriv he

/-- A normalized compactly supported smooth transverse field actually
produces a globally smooth isotopy. The signed moment translation is
then proved on its entire predicted safe time-space domain. -/
theorem exists_normalizedLocalFlow_of_compact_field
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (r : ℝ)
    (V : SmoothVectorField E M) (K : Set M) (hK : IsCompact K)
    (hSupport : ∀ x ∉ K, V.atPoint x = 0)
    (hNorm : ∀ x, |μ x| < r → (show ℝ from mfderiv IE IR μ x (V.atPoint x)) = 1) :
    ∃ ρ : Isotopy E M,
      (∀ x, IsMIntegralCurve (I := IE) (fun t ↦ ρ.atTime t x) V.atPoint) ∧
      ∃ A : NormalizedLocalFlow μ r, ∀ (t : ℝ) (x : M), A.flow (t,x) = ρ.atTime t x := by
  have hV₁ : ContMDiff IE 𝓘(ℝ,E).tangent 1
      (fun x ↦ (⟨x,V.atPoint x⟩ : TangentBundle IE M)) := V.smooth.of_le (by simp)
  obtain ⟨ρ,hγ,hgrp⟩ := globalSmoothFlow_of_compactSupport V.atPoint hV₁ K hK hSupport
    (CannasHarness.Smooth.Ch18RawLocalGerm.exists_localFlowGerm V)
  let Φ (p : ℝ × M) := ρ.atTime p.1 p.2
  have hΦ : Continuous Φ := ρ.smooth.continuous.comp continuous_swap
  let A : NormalizedLocalFlow μ r :=
    { flow := Φ
      cont := hΦ.continuousOn
      at_zero := fun x _ ↦ ρ.starts x
      trans := fun s t x _ _ _ ↦ (hgrp s t x).symm
      moment := fun t x hx ↦ by
        let γ (u : ℝ) := ρ.atTime u x
        let f (u : ℝ) := μ (γ u)
        have hγcont : Continuous γ := hΦ.comp (continuous_id.prodMk continuous_const)
        have hf : Continuous f := hμ.continuous.comp hγcont
        have hf0 : f 0 = μ x := congrArg μ (ρ.starts x)
        have hSafe : |f 0| + |t| < r := by
          rw [hf0]
          exact hx
        have hDer (u : ℝ) (hu : |f u| < r) : HasDerivAt f 1 u := by
          have h := moment_hasDerivAlongIntegral μ hμ V.atPoint γ (hγ x) u
          exact h.congr_deriv (hNorm (γ u) hu)
        have h := translates_of_deriv_one_in_band f hf r hDer t hSafe
        rwa [hf0] at h }
  exact ⟨ρ,hγ,A,fun _ _ ↦ rfl⟩

/-- A true entire-product collar is consequently constructed, not assumed.
Its forward map is the native smooth isotopy restricted to the zero
section and the indicated signed times. -/
theorem exists_compact_normalized_ambient_collar
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (r : ℝ) (hr : 0 < r)
    (V : SmoothVectorField E M) (K : Set M) (hK : IsCompact K)
    (hSupport : ∀ x ∉ K, V.atPoint x = 0)
    (hNorm : ∀ x, |μ x| < r → (show ℝ from mfderiv IE IR μ x (V.atPoint x)) = 1) :
    ∃ ρ : Isotopy E M, ∃ F : (ZeroLevel μ × TimeBand r) ≃ₜ Strip μ (r/2),
      (∀ p, μ (F p : M) = (p.2 : ℝ)) ∧
      ∀ p : ZeroLevel μ × TimeBand r, (F p : M) = ρ.atTime (p.2 : ℝ) (p.1 : M) := by
  obtain ⟨ρ,_,A,hA⟩ := exists_normalizedLocalFlow_of_compact_field μ hμ r V K hK hSupport hNorm
  refine ⟨ρ,flowCollarHomeomorph A hr hμ.continuous,flowCollar_readout A hr,?_⟩
  intro p
  exact hA (p.2 : ℝ) (p.1 : M)

end NativeDHCompactNormalizedManifoldCollar

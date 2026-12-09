import NativeDHCompactNormalizedManifoldCollar

/-! The actual normalized ambient collar is equivariant if the given
compactly supported normal field is invariant. Equivariance is derived
via native uniqueness of the genuine integral curves; no equivariant
collar or equivariant flow is assumed (Cannas Lemma 30.6). -/
set_option autoImplicit false
set_option maxHeartbeats 270000
noncomputable section
open Set ContinuousLinearMap
open scoped Manifold ContDiff
open CannasHarness.Smooth (SmoothVectorField Isotopy)
open NativeDHTranslationFlowCollar NativeDHCompactNormalizedManifoldCollar
namespace NativeDHEquivariantNormalizedCollar

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Any smooth map that preserves the actual autonomous tangent field
commutes with its genuine global flow, by uniqueness. -/
theorem invariant_field_flow_commutes
    (V : SmoothVectorField E M) (ρ : Isotopy E M)
    (hTraj : ∀ x, IsMIntegralCurve (I := IE) (fun t ↦ ρ.atTime t x) V.atPoint)
    (a : M → M) (ha : ContMDiff IE IE 1 a)
    (hPush : ∀ x, mfderiv IE IE a x (V.atPoint x) = V.atPoint (a x))
    (x : M) (t : ℝ) :
    a (ρ.atTime t x) = ρ.atTime t (a x) := by
  let γ (u : ℝ) := ρ.atTime u x
  have hγa : IsMIntegralCurve (I := IE) (fun u ↦ a (γ u)) V.atPoint := by
    intro u
    let L := mfderiv IE IE a (γ u)
    have had : HasMFDerivAt IE IE a (γ u) L :=
      (ha.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h := had.comp u (hTraj x u)
    have he : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (γ u))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (a (γ u))) := by
      apply ContinuousLinearMap.ext
      intro b
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply,map_smul,show L (V.atPoint (γ u)) = _ from hPush _]
    exact (congrArg (fun P : ℝ →L[ℝ] TangentSpace IE (a (γ u)) ↦
      HasMFDerivAt IR IE (fun s ↦ a (γ s)) u P) he).mp h
  have hStart : a (γ 0) = ρ.atTime 0 (a x) := by
    simp only [γ,ρ.starts]
  have hV₁ : ContMDiff IE 𝓘(ℝ,E).tangent 1
      (fun p ↦ (⟨p,V.atPoint p⟩ : TangentBundle IE M)) := V.smooth.of_le (by simp)
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (I := IE) (t₀ := (0 : ℝ)) hV₁ hγa (hTraj (a x)) hStart) t

variable [FiniteDimensional ℝ E]

/-- A moment-preserving ambient action whose transformations preserve the
normalized field automatically acts equivariantly on the entire product
collar constructed by the native flow. No symplectic correction asserted. -/
theorem exists_equivariant_ambient_collar_of_compact_invariant_normalized
    {G : Type*} (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (r : ℝ) (hr : 0 < r)
    (V : SmoothVectorField E M) (K : Set M) (hK : IsCompact K)
    (hSupport : ∀ x ∉ K, V.atPoint x = 0)
    (hNorm : ∀ x, |μ x| < r → (show ℝ from mfderiv IE IR μ x (V.atPoint x)) = 1)
    (a : G → M → M) (ha : ∀ g, ContMDiff IE IE 1 (a g))
    (hμa : ∀ g x, μ (a g x) = μ x)
    (hPush : ∀ g x, mfderiv IE IE (a g) x (V.atPoint x) = V.atPoint (a g x)) :
    ∃ F : (ZeroLevel μ × TimeBand r) ≃ₜ Strip μ (r/2),
      (∀ p, μ (F p : M) = (p.2 : ℝ)) ∧
      ∀ (g : G) (p : ZeroLevel μ × TimeBand r),
       (F (⟨a g p.1,(hμa g p.1).trans p.1.property⟩,p.2) : M) = a g (F p : M) := by
  obtain ⟨ρ,hγ,A,hA⟩ :=
    exists_normalizedLocalFlow_of_compact_field μ hμ r V K hK hSupport hNorm
  refine ⟨flowCollarHomeomorph A hr hμ.continuous,flowCollar_readout A hr,?_⟩
  intro g p
  change A.flow (p.2,a g p.1) = a g (A.flow (p.2,p.1))
  rw [hA,hA]
  exact (invariant_field_flow_commutes V ρ hγ (a g) (ha g) (hPush g) p.1 p.2).symm

end NativeDHEquivariantNormalizedCollar

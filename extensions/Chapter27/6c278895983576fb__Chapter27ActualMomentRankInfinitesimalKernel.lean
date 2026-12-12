import CannasHarness.Chapter27NativeMomentCriticalComponents
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeMomentRegularity
open Ch27GeneralConvexity

section Linear
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Underlying algebraic dual map for genuine continuous covectors. -/
def forgetNativeContinuousDual : (D →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ D where
  toFun := ContinuousLinearMap.toLinearMap
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Rank failure of an actual map to the dual of a finite-dimensional
model yields an actual nonzero annihilating vector in that original
model, not merely an abstract nonzero covector on an auxiliary image. -/
theorem actual_dual_map_rank_failure_has_native_annihilator [FiniteDimensional ℝ D]
    (A : E →L[ℝ] (D →L[ℝ] ℝ)) (hn : ¬Surjective A) :
    ∃ X : D, X≠0 ∧ ∀ u : E, A u X=0 := by
  let T : (D →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ D := forgetNativeContinuousDual
  let L : E →ₗ[ℝ] Module.Dual ℝ D := T.comp A.toLinearMap
  have hL : ¬Surjective L := by
    intro hSurj
    apply hn
    intro ℓ
    obtain ⟨u,hu⟩ := hSurj (T ℓ)
    refine ⟨u,ContinuousLinearMap.ext ?_⟩
    intro X
    exact congrArg (fun f : Module.Dual ℝ D => f X) hu
  have hProper : LinearMap.range L<⊤ :=
    lt_top_iff_ne_top.mpr (fun h => hL (LinearMap.range_eq_top.mp h))
  obtain ⟨φ,hφ,hKernel⟩ := (LinearMap.range L).exists_le_ker_of_lt_top hProper
  let Q := Module.evalEquiv ℝ D
  obtain ⟨X,hX⟩ := Q.surjective φ
  have hX0 : X≠0 := by
    intro hx
    apply hφ
    rw [hx,map_zero] at hX
    exact hX.symm
  refine ⟨X,hX0,?_⟩
  intro u
  have hmem : L u∈LinearMap.ker φ := hKernel ⟨u,rfl⟩
  have he : φ (L u)=0 := hmem
  rw [← hX] at he
  exact he
end Linear

section Geometry
variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual native differential of evaluation of the original moment
map at a constant genuine model vector. -/
theorem actual_native_moment_component_derivative (μ : M → D →L[ℝ] ℝ)
    (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ) (X : D) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p =
      (ContinuousLinearMap.apply ℝ ℝ X).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) := by
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hL : MDifferentiableAt 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) L (μ p) :=
    L.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp p hL (h.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,L.fderiv] at hd
  exact hd

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

/-- Exact native regular-point criterion: surjectivity of the ORIGINAL
dual-valued moment derivative is equivalent to no genuine nonzero
infinitesimal stabilizer. Both directions work for general Hamiltonian
native group actions; no effectivity/toric hypothesis. -/
theorem actual_native_moment_surjective_iff_no_infinitesimal_stabilizer
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (p : M) :
    Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) ↔
      ∀ X : D, X≠0 → ψ.fundamental X p≠0 := by
  let A : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p
  change Surjective A ↔ _
  constructor
  · intro hS X hX hFix
    have h0 := (moment_component_critical_iff ψ w μ hμ X p).mpr hFix
    rw [actual_native_moment_component_derivative μ hμ.smooth X p] at h0
    let Q := Module.evalEquiv ℝ D
    have hQ : Q X=0 := by
      apply LinearMap.ext
      intro ℓ
      obtain ⟨u,hu⟩ := hS ℓ.toContinuousLinearMap
      have he := congrArg (fun L : E →L[ℝ] ℝ => L u) h0
      change A u X=0 at he
      rw [hu] at he
      exact he
    exact hX (Q.injective (by simpa only [map_zero] using hQ))
  · intro h
    by_contra hNS
    obtain ⟨X,hX,hA⟩ := actual_dual_map_rank_failure_has_native_annihilator A hNS
    have hD : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 := by
      rw [actual_native_moment_component_derivative μ hμ.smooth X p]
      change (ContinuousLinearMap.apply ℝ ℝ X).comp A=0
      apply ContinuousLinearMap.ext
      exact hA
    exact h X hX ((moment_component_critical_iff ψ w μ hμ X p).mp hD)

#print axioms actual_dual_map_rank_failure_has_native_annihilator
#print axioms actual_native_moment_component_derivative
#print axioms actual_native_moment_surjective_iff_no_infinitesimal_stabilizer
end Geometry
end CannasHarness.Smooth.Ch27NativeMomentRegularity

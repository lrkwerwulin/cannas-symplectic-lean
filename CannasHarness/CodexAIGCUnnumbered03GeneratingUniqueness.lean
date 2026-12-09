import CannasHarness.CodexAIGCUnnumbered03
import CannasHarness.CodexAIGCUnnumbered26HamiltonianExact

/-! Cannas da Silva §3.2, printed p. 17, PDF p. 25 b006: two smooth generating
functions have the same cotangent graph exactly when their difference is locally
constant. Neither simple connectedness nor connectedness is needed for uniqueness. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A cotangent section is uniquely determined by its actual image. -/
theorem cotangentSectionGraph_injective :
    Function.Injective (cotangentSectionGraph (E := E) (M := M)) := by
  intro μ ν h
  funext p
  have hp : cotangentSection μ p ∈ cotangentSectionGraph ν := by
    rw [← h]
    exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hp
  have hqp : q = p := congrArg (fun z : CotangentBundle E M ↦ z.proj) hq
  subst q
  change Bundle.TotalSpace.mk p _ = Bundle.TotalSpace.mk p _ at hq
  exact (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.injective (eq_of_heq (Bundle.TotalSpace.mk.inj hq.symm).2)

/-- Source uniqueness clause, stated on the actual ranges of the differentials. -/
theorem cotangentGeneratingGraph_eq_iff_locallyConstant_sub
    {f g : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g) :
    cotangentSectionGraph (cotangentGeneratingDifferential (E := E) f) =
        cotangentSectionGraph (cotangentGeneratingDifferential (E := E) g) ↔
      IsLocallyConstant (f - g) := by
  let D (u : M → ℝ) (p : M) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u p
  have sub_eq (p : M) : D (f - g) p = D f p - D g p :=
    mfderiv_sub (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  constructor
  · intro h
    apply Ch26HamiltonianExact.scalar_locallyConstant_of_zeroDifferential
      (⟨f - g, hf.sub hg⟩ : Ch26HamiltonianExact.SmoothHamiltonians E M)
    intro p
    change D (f - g) p = 0
    rw [sub_eq, sub_eq_zero]
    exact (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).injective
        (congrFun (cotangentSectionGraph_injective h) p)
  · intro h
    congr 1
    funext p
    have he : (f - g) =ᶠ[𝓝 p] (fun _ : M ↦ (f - g) p) :=
      (IsLocallyConstant.iff_eventually_eq (f - g)).mp h p
    have hz : D (f - g) p = 0 :=
      (he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))).trans (mfderiv_const)
    rw [sub_eq, sub_eq_zero] at hz
    exact congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)) hz

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.cotangentSectionGraph_injective
#print axioms CannasHarness.Smooth.cotangentGeneratingGraph_eq_iff_locallyConstant_sub

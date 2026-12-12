import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27GeneralConvexity

section NativeFermat
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Fermat's criterion on the actual manifold, proved through its actual
native inverse chart, not postulated as a critical-point witness. -/
theorem native_local_max_derivative_zero (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : M) (hm : IsLocalMax f p) :
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p) = 0 := by
  let e := chartAt E p
  let y := e p
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : y ∈ e.target := e.map_source hp
  have he : e.symm y = p := e.left_inv hp
  have hd := mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  have hm' : IsLocalMax f (e.symm y) := by simpa only [he] using hm
  have hc : IsLocalMax (f ∘ e.symm) y := hm'.comp_continuous
    ((hd.mdifferentiableAt_symm hy).continuousAt)
  let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (e.symm y)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have hraw := (hf.mdifferentiableAt (x := e.symm y) (by simp)).hasMFDerivAt.comp y
    (hd.mdifferentiableAt_symm hy).hasMFDerivAt
  have hAF : A.comp L = 0 := hc.hasFDerivAt_eq_zero hraw.hasFDerivAt
  have hsurj : Function.Surjective L := hd.symm.mfderiv_surjective hy
  have hA : A = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := hsurj v
    have hh := congrArg (fun K : E →L[ℝ] ℝ => K u) hAF
    change A (L u) = 0 at hh
    rw [hu] at hh
    exact hh
  change (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (e.symm y)) = 0 at hA
  have hpoint := congrArg (fun q : M =>
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f q)) he
  exact hpoint.symm.trans hA

#print axioms native_local_max_derivative_zero
end NativeFermat

section Components
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual differential of a moment component vanishes EXACTLY when
its genuine fundamental vector vanishes. This is not full-G fixation
and does not assume an effective/toric action. -/
theorem moment_component_critical_iff (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (X : D) (p : M) :
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0 ↔
      ψ.fundamental X p = 0 := by
  constructor
  · intro hz
    apply w.isSymplectic.2.2 p (ψ.fundamental X p)
    intro v
    have hh := hμ.hamiltonian X p v
    have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hz
    exact hh.symm.trans he
  · intro hz
    apply ContinuousLinearMap.ext
    intro v
    have he := congrArg (fun u : E =>
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![u,v]) hz
    exact (hμ.hamiltonian X p v).trans
      (he.trans ((w.form p).map_coord_zero (0 : Fin 2) rfl))

/-- Exact equality of the actual critical set and zero-field locus.
No Morse-Bott, submanifold, even-index or connected-fiber claim is made. -/
theorem moment_component_critical_set (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (X : D) :
    {p | (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0} =
      {p | ψ.fundamental X p = 0} := by
  ext p
  exact moment_component_critical_iff ψ w μ hμ X p

/-- Every native local maximum is a zero of the actual fundamental field,
without turning that zero into a full-torus fixed-point assumption. -/
theorem moment_component_local_max_zero (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (X : D) (p : M)
    (hm : IsLocalMax (fun q => μ q X) p) : ψ.fundamental X p = 0 :=
  (moment_component_critical_iff ψ w μ hμ X p).mp
    (native_local_max_derivative_zero (fun q => μ q X)
      (hμ.smooth.clm_apply contMDiff_const) p hm)

/-- Genuine extrema exist on compact M, and their fundamental fields
vanish by the actual native moment equation. No critical point is supplied. -/
theorem moment_component_attains_max_zero [CompactSpace M] [Nonempty M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : D) :
    ∃ p : M, (∀ q : M, μ q X ≤ μ p X) ∧ ψ.fundamental X p = 0 := by
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p => μ p X) :=
    hμ.smooth.clm_apply contMDiff_const
  obtain ⟨p,_hp,hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set M).Nonempty)
    hf.continuous.continuousOn
  exact ⟨p,fun q => hmax (mem_univ q),
    moment_component_local_max_zero ψ w μ hμ X p (hmax.isLocalMax univ_mem)⟩

/-- The genuine scalar image is convex for every continuous moment
component on connected M (the book's B_1 step only, NOT connected levels). -/
theorem moment_component_image_convex [PreconnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : D) :
    Convex ℝ (range (fun p => μ p X)) := by
  apply IsPreconnected.convex
  exact isPreconnected_range (hμ.smooth.clm_apply contMDiff_const).continuous

#print axioms moment_component_critical_iff
#print axioms moment_component_critical_set
#print axioms moment_component_local_max_zero
#print axioms moment_component_attains_max_zero
#print axioms moment_component_image_convex
end Components
end CannasHarness.Smooth.Ch27GeneralConvexity

import CannasHarness.NativeConnectedSingularFibers
import CannasHarness.DenseLineClosedConvex

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeMomentConvexity
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27IntegralMomentPullback
open Ch27IntegralPivot Ch27MomentDirectionCoordinates Ch27MomentDualCoordinate
open Ch27NativeRegularPointDensity Ch27NativeConnectedSingularFibers Ch27JointRegularLocalOpen
open CannasHarness.SingularSegmentAssembly CannasHarness.DenseLineClosedConvex

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [BaireSpace M]

/-- Convex image of the actual Hamiltonian torus moment map, under absence
of a global infinitesimal kernel. A finite global kernel is allowed. -/
theorem actualMomentMap_convex_range_succ_infinitesimal (n : ℕ) :
    letI := periodOneTorusChartedSpace (n+1)
    letI := periodOneTorus_lieGroup (n+1)
    ∀ (ψ : SmoothAction (TorusVector (n+1)) (PeriodOneGroup (n+1)) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector (n+1) →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ψ.IsSymplectic w →
      (∀ X : TorusVector (n+1), X ≠ 0 → ∃ p : M, ψ.fundamental X p ≠ 0) →
      Convex ℝ (range μ) := by
  classical
  letI := periodOneTorusChartedSpace (n+1)
  letI := periodOneTorus_lieGroup (n+1)
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ heff
  have ih := actualMomentMap_all_fibers_preconnected_infinitesimal (E := E) (M := M) n
  let V := TorusVector (n+1)
  let W := V →L[ℝ] ℝ
  let f : M → V := dualCoords ∘ μ
  let e₀ := dualCoordinateEquiv (n+1)
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f :=
    e₀.toContinuousLinearMap.contDiff.contMDiff.comp hm.smooth
  have hr := actualMomentMap_dense_regularPoints (n+1) ψ w μ hm heff
  have hIm (U : Set M) (hU : IsOpen U) (hnU : U.Nonempty) :
      ∃ O : Set V, IsOpen O ∧ O.Nonempty ∧ O ⊆ f '' U := by
    obtain ⟨p,hp,hpr⟩ := hr.exists_mem_open hU hnU
    have hpr' : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p : E →L[ℝ] W) := hp
    let eL : W →L[ℝ] V := e₀.toContinuousLinearMap
    have he₀ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ eL := eL.contDiff.contMDiff
    have hdp := mfderiv_comp p (he₀.mdifferentiableAt (by simp))
      (hm.smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, eL.fderiv] at hdp
    let L : E →L[ℝ] V := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) f p
    have hL : Surjective L := by
      change L = eL.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p) at hdp
      rw [hdp]
      exact e₀.surjective.comp hpr'
    have hder : HasFDerivAt (f ∘ (chartAt E p).symm) L (chartAt E p p) :=
      hasFDerivAt_in_chart_of_mdifferentiable (hf.mdifferentiableAt (by simp))
    have him := manifold_joint_locally_open f hf p L hL hder U hU hpr
    obtain ⟨O,hsub,hO,ho⟩ := mem_nhds_iff.mp him
    exact ⟨O,hO,⟨f p,ho⟩,hsub⟩
  let D := integralLines n
  let pick (x : V) : Fin (n+1) → ℤ := if h : x ∈ D then Classical.choose h else fun _ ↦ 1
  have hpick (x : V) : pick x ≠ 0 := by
    by_cases h : x ∈ D
    · have hh : pick x = Classical.choose h := dif_pos h
      rw [hh]
      exact (Classical.choose_spec h).1
    · intro hz
      have hh := congrFun hz (0 : Fin (n+1))
      have hf0 : pick x = fun _ ↦ (1 : ℤ) := dif_neg h
      rw [hf0] at hh
      exact one_ne_zero hh
  have hhas (x : V) : ∃ j, pick x j ≠ 0 := by
    by_contra! h
    exact hpick x (funext h)
  let j (x : V) := Classical.choose (hhas x)
  have hj (x : V) : pick x (j x) ≠ 0 := Classical.choose_spec (hhas x)
  let e (x : V) := pivotSplit (pick x) (j x) (hj x)
  let A (x : V) := pivotPrefix (pick x) (j x)
  let μ₂ (x : V) : M → TorusVector n →L[ℝ] ℝ := pullbackCovector (A x) ∘ μ
  let G (x : V) : M → TorusVector n := dualCoords ∘ μ₂ x
  have hkill : ∀ d ∈ D, (e d d).1 = 0 := by
    intro d hd
    change pivotDual (pick d) (j d) d = 0
    apply (pivotDual_zero_iff _ _ (hj d) d).2
    have hh : pick d = Classical.choose hd := dif_pos hd
    rw [hh]
    exact (Classical.choose_spec hd).2
  have hG (d : V) (p : M) : G d p = (e d (f p)).1 := by
    change dualCoords (pullbackCovector (A d) (μ p)) = (e d (f p)).1
    rw [pivotPrefix_dualCoords]
    rfl
  have hLevel (d : V) (b : TorusVector n) : IsPreconnected (partialLevel f (e d) b) := by
    have hEff (X : TorusVector n) (hX : X ≠ 0) :
        ∃ p : M, (pullbackAction (A d) ψ).fundamental X p ≠ 0 := by
      have hAX : matrixCLM (A d) X ≠ 0 := by
        intro hx
        apply hX
        apply pivotPrefix_injective (pick d) (j d) (hj d)
        rw [hx, map_zero]
      obtain ⟨p,hp⟩ := heff _ hAX
      exact ⟨p, by rwa [pullbackAction_fundamental]⟩
    have h := ih (pullbackAction (A d) ψ) w (μ₂ d)
      (pullbackAction_isMomentMap (A d) ψ w μ hm) (pullbackAction_isSymplectic (A d) ψ w hψ)
      hEff ((dualCoordinateEquiv n).symm b)
    have hEq : partialLevel f (e d) b = μ₂ d ⁻¹' {(dualCoordinateEquiv n).symm b} := by
      ext p
      change (e d (f p)).1 = b ↔ μ₂ d p = (dualCoordinateEquiv n).symm b
      rw [← hG]
      constructor
      · intro hp
        apply (dualCoordinateEquiv n).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hp
      · intro hp
        change dualCoordinateEquiv n (μ₂ d p) = b
        rw [hp, ContinuousLinearEquiv.apply_symm_apply]
    rwa [hEq]
  have htop := convex_range_of_dense_connected_slices f hf.continuous D
    (integralLines_dense n) e hkill hIm (fun d _ b ↦ hLevel d b)
  have he : e₀ ⁻¹' range f = range μ := by
    ext p
    change (∃ x, e₀ (μ x) = e₀ p) ↔ (∃ x, μ x = p)
    simp [e₀.injective.eq_iff]
  rw [← he]
  exact htop.linear_preimage e₀.toLinearEquiv.toLinearMap

end CannasHarness.Smooth.Ch27NativeMomentConvexity

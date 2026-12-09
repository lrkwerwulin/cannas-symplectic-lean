import CannasHarness.CodexAIGCChapter27TorusFreeOrbitDifferential
import CannasHarness.CodexAIGCChapter27TorusDenseFree
import CannasHarness.CodexAIGCChapter23MomentImage
import CannasHarness.CodexAIGCChapter27RegularMomentLocalInterior

/-! Cannas da Silva §§27.1–27.2, January 2006, pp.170–171.
For the original effective unit-period torus action on a connected
Hamiltonian manifold, the actual full-rank moment points are dense.
The original moment image has nonempty ambient interior and is
contained in its closure, with equality of the image and the
closure of its interior for the compact source in the book. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27DenseRegularMoment

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27TorusDenseFree
open Ch27TorusFreeOrbitDifferential Ch23MomentImage Ch27RegularMomentLocalInterior

private theorem torusContinuousDual_finrank (n : ℕ) :
    Module.finrank ℝ (TorusVector n →L[ℝ] ℝ) = n := by
  let e : Module.Dual ℝ (TorusVector n) ≃ₗ[ℝ] (TorusVector n →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  calc
    _ = Module.finrank ℝ (Module.Dual ℝ (TorusVector n)) := e.finrank_eq.symm
    _ = Module.finrank ℝ (TorusVector n) := Subspace.dual_finrank_eq
    _ = n := (Module.finrank_pi ℝ).trans (Fintype.card_fin n)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual moment differential of the original Hamiltonian
action surjects at a native free point, hence has rank exactly n. -/
theorem periodOneTorus_moment_surjective_and_rank_of_free (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      ∀ p : M, ψ.stabilizer p = ⊥ →
        Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n →L[ℝ] ℝ) μ p) ∧
        Module.finrank ℝ (momentLinear (E := E) μ p).range = n := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm p hp
  have ho : Function.Injective (orbitLinear ψ p) := by
    change Function.Injective (show TorusVector n →L[ℝ] E from
      mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1)
    exact periodOneTorus_orbitDifferential_injective_of_free ψ p hp
  have hs : Function.Surjective (momentLinear (E := E) μ p) :=
    (moment_surjective_iff_orbit_injective ψ w μ hm p).mpr ho
  have htop : (momentLinear (E := E) μ p).range = ⊤ := LinearMap.range_eq_top.mpr hs
  refine ⟨hs,?_⟩
  rw [htop,finrank_top]
  exact torusContinuousDual_finrank n

variable [T2Space M] [ConnectedSpace M]

/-- Density of genuine regular points and ambient accessibility of
the actual moment image for an effective connected original action. -/
theorem effective_periodOneTorus_dense_regular_moment (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      (∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, ψ.action g p ≠ p) →
      Dense {p : M | Function.Surjective (mfderiv 𝓘(ℝ,E)
        𝓘(ℝ,TorusVector n →L[ℝ] ℝ) μ p)} ∧
      (interior (range μ)).Nonempty ∧ range μ ⊆ closure (interior (range μ)) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm heff
  let S : Set M := {p : M | Function.Surjective
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n →L[ℝ] ℝ) μ p)}
  have hf : Dense {p : M | ψ.stabilizer p = ⊥} :=
    (effective_periodOneTorus_dense_Gdelta_free n ψ heff).1
  have hsub : {p : M | ψ.stabilizer p = ⊥} ⊆ S := by
    intro p hp
    exact (periodOneTorus_moment_surjective_and_rank_of_free n ψ w μ hm p hp).1
  have hd : Dense S := hf.mono hsub
  refine ⟨hd,?_,moment_range_subset_closure_interior_of_dense_regular ψ w μ hm hd⟩
  obtain ⟨p,hp⟩ := hd.nonempty
  refine ⟨μ p,?_⟩
  simpa only [image_univ] using
    (regular_moment_mem_interior_image ψ w μ hm p hp (s := univ) Filter.univ_mem)

/-- For the actual compact connected source, the original image
equals the closure of its ambient interior. This is not convexity. -/
theorem compact_effective_periodOneTorus_moment_range_eq_closure_interior
    [CompactSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      (∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, ψ.action g p ≠ p) →
      range μ = closure (interior (range μ)) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm heff
  apply Set.Subset.antisymm
  · exact (effective_periodOneTorus_dense_regular_moment n ψ w μ hm heff).2.2
  · exact closure_minimal interior_subset (isCompact_range hm.smooth.continuous).isClosed

end CannasHarness.Smooth.Ch27DenseRegularMoment

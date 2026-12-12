import CannasHarness.Chapter30ActualProperMomentCompactSupport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_actual_native_open_normalized_section
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (p : M)
    (hReg : Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p)) :
    ∃ (U : Set M) (V : (q : M) → TangentSpace 𝓘(ℝ,E) q),
      IsOpen U ∧ p∈U ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
        (fun q => (⟨q,V q⟩ : TangentBundle 𝓘(ℝ,E) M)) U ∧
      ∀ q∈U, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ q) (V q)=1 :=
  actual_native_local_normalized_moment_field μ hμ p hReg

variable [FiniteDimensional ℝ E] [T2Space M]

theorem raw_proper_moment_actual_positive_width_compact_normal
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (hProper : IsProperMap μ)
    (hReg : ∀ p, μ p=0 → Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p)) :
    ∃ ε>0, ∃ V : SmoothVectorField E M,
      IsCompact (closure {p | V.atPoint p≠0}) ∧
      ∀ p, μ p∈Metric.closedBall (0:ℝ) ε →
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) (V.atPoint p)=1 := by
  obtain ⟨c,V,hD,_hBand,hC⟩ := actual_proper_moment_compact_supported_transverse_field μ hμ hProper hReg
  exact ⟨c.rIn,c.rIn_pos,V,hC,fun p hp => (hD p).trans (c.one_of_mem_closedBall hp)⟩

variable {G F Z : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]

/-- Original zero-level data, with no separate supplied initial
regularity, produce a true global compactly supported field and
normalization on a positive-width moment band. -/
theorem raw_original_free_proper_zero_has_global_moment_normal
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (hProper : IsProperMap μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    ∃ (c : ContDiffBump (0:ℝ)) (V : SmoothVectorField E M),
      (∀ p, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) (V.atPoint p)=c (μ p)) ∧
      closure {p | V.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut ∧
      IsCompact (closure {p | V.atPoint p≠0}) := by
  apply actual_proper_moment_compact_supported_transverse_field μ hμ hProper
  intro p hp
  have hpK : p∈range i.inclusion := by rw [hLevel]; exact Set.mem_singleton_iff.mpr hp
  obtain ⟨z,hz⟩ := hpK
  rw [← hz]
  exact actual_circle_moment_derivative_surjective_of_free ψ w μ (i.inclusion z)
    (actual_circle_ambient_free_on_embedded_level ψ φ i hI hFree z) (hHam (i.inclusion z))

#print axioms raw_actual_native_open_normalized_section
#print axioms raw_proper_moment_actual_positive_width_compact_normal
#print axioms raw_original_free_proper_zero_has_global_moment_normal
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

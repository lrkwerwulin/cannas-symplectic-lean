import CannasHarness.Chapter30ActualEquivariantCompactMomentField

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function Topology MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {E G : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsTopologicalGroup G] in
/-- True smoothness of the exact integral in the original native
fiber, not existence of a smooth section with unidentified values. -/
theorem raw_exact_pullback_integral_is_native_smooth
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (ψ : SmoothAction ℝ G E M) (V : SmoothVectorField E M) :
    ContMDiff IE (IE).tangent ∞ (fun p => (⟨p,
      (show E from ∫ g, (show E from nativeActionPullbackSection ψ V p g) ∂ν)⟩ :
      TangentBundle IE M)) :=
  native_compact_average_tangent_smooth ν hν _ (native_action_pullback_section_smooth ψ V)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Independently test the actual proper-band support and normalized
derivative for the genuine invariant field, not only a linear law. -/
theorem raw_exact_invariant_proper_moment_band_normal
    (ψ : SmoothAction ℝ G E M) (μ : M → ℝ)
    (hμ : ContMDiff IE 𝓘(ℝ,ℝ) ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (hReg : ∀ p, μ p=0 → Surjective (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p)) :
    ∃ (c : ContDiffBump (0:ℝ)) (W : SmoothVectorField E M),
      (∀ g p, (show E from W.atPoint (ψ.action g p))=
        (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p) (W.atPoint p)) ∧
      (∀ p, (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) (W.atPoint p)=c (μ p)) ∧
      closure {p | W.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut ∧
      IsCompact (closure {p | W.atPoint p≠0}) :=
  actual_proper_moment_equivariant_compact_transverse_field ψ μ hμ hProper hInv hReg

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [PreconnectedSpace G]

/-- Original free moment zero data yield actual smooth compactly
supported equivariant normalized field on a positive-width band,
with actual normalized Haar and no stipulated derivative rank. -/
theorem raw_original_free_zero_equivariant_positive_band
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE 𝓘(ℝ,ℝ) ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    ∃ ε>0, ∃ W : SmoothVectorField E M,
      (∀ g p, (show E from W.atPoint (ψ.action g p))=
        (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p) (W.atPoint p)) ∧
      (∀ p, μ p∈Metric.closedBall (0:ℝ) ε →
        (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) (W.atPoint p)=1) ∧
      IsCompact (closure {p | W.atPoint p≠0}) := by
  have hReg (p : M) (hp : μ p=0) :
      Surjective (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) := by
    have hpK : p∈range i.inclusion := by rw [hLevel]; exact Set.mem_singleton_iff.mpr hp
    obtain ⟨z,hz⟩ := hpK
    rw [← hz]
    exact actual_circle_moment_derivative_surjective_of_free ψ w μ (i.inclusion z)
      (actual_circle_ambient_free_on_embedded_level ψ φ i hI hFree z) (hHam (i.inclusion z))
  obtain ⟨c,W,hEq,hD,_hSup,hComp⟩ :=
    actual_proper_moment_equivariant_compact_transverse_field ψ μ hμ hProper hInv hReg
  exact ⟨c.rIn,c.rIn_pos,W,hEq,fun p hp => (hD p).trans (c.one_of_mem_closedBall hp),hComp⟩

#print axioms raw_exact_pullback_integral_is_native_smooth
#print axioms raw_exact_invariant_proper_moment_band_normal
#print axioms raw_original_free_zero_equivariant_positive_band
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

import CannasHarness.Chapter30ActualEquivariantSmoothMomentTube

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {G E : Type} {M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod 𝓘(ℝ,F) IR

/-- On the original smooth free zero level and proper moment: an
actual native C∞ map both ways on the entire band, exact inverse
moment coordinate, exact zero section, and full original action
equivariance. No flow or derivative-rank premise. -/
theorem raw_actual_original_equivariant_diffeomorph_entire_moment_band
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    ∃ (δ : ℝ) (hδ : 0<δ)
      (e : Diffeomorph IZ IE (Z × nativeMomentInterval δ) (nativeMomentBand μ hμ.continuous δ) ∞),
      ContMDiff IZ IE ∞ (fun z => (e z : M)) ∧
      ContMDiff IE IZ ∞ (e.symm : nativeMomentBand μ hμ.continuous δ → Z × nativeMomentInterval δ) ∧
      (∀ p, (e.symm p).2.val=μ (p:M)) ∧
      (∀ z, (e (z,⟨0,(show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩)⟩) : M)=i.inclusion z) ∧
      ∀ g z t, (e (φ.action g z,t) : M)=ψ.action g (e (z,t) : M) := by
  obtain ⟨δ,hδ,e,hM,hZ,hEq⟩ :=
    actual_original_free_circle_moment_smooth_tube ψ φ w μ hμ hProper hInv i hLevel hI hFree hHam
  refine ⟨δ,hδ,e,contMDiff_subtype_val.comp e.contMDiff,e.symm.contMDiff,?_,hZ,hEq⟩
  intro p
  have h := hM (e.symm p).1 (e.symm p).2
  rw [Prod.eta,e.apply_symm_apply] at h
  exact h.symm

#print axioms raw_actual_original_equivariant_diffeomorph_entire_moment_band
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

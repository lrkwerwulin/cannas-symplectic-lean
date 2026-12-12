import CannasHarness.Chapter30ActualSmoothMomentBandInverse
import CannasHarness.Chapter30ActualCompleteFlowMomentAndEquivariance
import CannasHarness.Chapter30ActualEquivariantCompactMomentField

/-! Actual equivariant native C∞ diffeomorphism between the
original free zero level times a positive-width interval and the
entire original moment band, with exact moment and proper level
presentation. This remains distinct from symplectic comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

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

theorem actual_original_free_circle_moment_smooth_tube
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
      (∀ z t, μ (e (z,t) : M)=(t:ℝ)) ∧
      (∀ z, (e (z,⟨0,(show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩)⟩) : M)=i.inclusion z) ∧
      ∀ g z t, (e (φ.action g z,t) : M)=ψ.action g (e (z,t) : M) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hReg (p : M) (hp : μ p=0) :
      Surjective (show E →L[ℝ] ℝ from mfderiv IE IR μ p) := by
    have hpK : p∈range i.inclusion := by rw [hLevel]; exact Set.mem_singleton_iff.mpr hp
    obtain ⟨z,rfl⟩ := hpK
    exact actual_circle_moment_derivative_surjective_of_free ψ w μ (i.inclusion z)
      (actual_circle_ambient_free_on_embedded_level ψ φ i hI hFree z) (hHam (i.inclusion z))
  obtain ⟨c,V,hVeq,hVD,_hSup,hVC⟩ :=
    actual_proper_moment_equivariant_compact_transverse_field ψ μ hμ hProper hInv hReg
  obtain ⟨P,hP⟩ := actual_native_smooth_compactly_supported_complete_flow V hVC
  let δ := c.rIn/3
  have hδ : 0<δ := by dsimp [δ]; linarith [c.rIn_pos]
  have hδc : 2*δ<c.rIn := by dsimp [δ]; linarith [c.rIn_pos]
  have hClock (p : M) (hp : μ p∈Ioo (-δ) δ) (t : ℝ) (ht : t∈Ioo (-δ) δ) :
      μ (P.eval (p,t))=μ p+t :=
    actual_native_complete_flow_moment_translation V P μ hμ c hVD δ hδ hδc p hp t ht
  obtain ⟨e,hF,hM,_hInvT,_hInvZ⟩ := actual_smooth_moment_band_inverse V P hP i μ hμ hLevel δ hδ hClock
  refine ⟨δ,hδ,e,hM,?_,?_⟩
  · intro z
    rw [hF]
    exact P.zero _
  · intro g z t
    rw [hF,hF,hI]
    exact actual_native_complete_flow_equivariant ψ V P hVeq g (i.inclusion z) (t:ℝ)

#print axioms actual_original_free_circle_moment_smooth_tube
end CannasHarness.Smooth.Ch30ActualCircleCoupling

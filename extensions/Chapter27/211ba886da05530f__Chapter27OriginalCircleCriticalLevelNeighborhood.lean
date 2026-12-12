import CannasHarness.Chapter27ActualCriticalNativeBoxLevelTransport
import CannasHarness.Chapter27OriginalCircleSignedSquareNormalForm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27CriticalSlices
open Ch27MorseGenerator Ch27OriginalSignedNormal

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original circle moment component at an ACTUAL critical point:
an arbitrary small original open neighborhood contains a smaller real
open Morse box whose entire nearby level-slices are either empty or
path connected. The available signs are decided by the true signed
model from the same original Hessian, simultaneously for all smaller
neighborhoods of this point. No input chart, dimension, connected
slice, or circle normal form is supplied. -/
theorem exists_original_circle_critical_box_level_topology
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hcrit : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ nminus nplus : ℕ, nminus ≠ 1 ∧ nplus ≠ 1 ∧
      ∀ A : Set M, IsOpen A → p ∈ A →
      ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ A ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, |t - μ p X| < δ →
          ((W ∩ (fun q : M => μ q X) ⁻¹' {t}) = ∅ ∨
            IsPathConnected (W ∩ (fun q : M => μ q X) ⁻¹' {t})) ∧
          (((W ∩ (fun q : M => μ q X) ⁻¹' {t}).Nonempty) ↔
            t = μ p X ∨ (t < μ p X ∧ 0 < nminus) ∨ (μ p X < t ∧ 0 < nplus)) := by
  obtain ⟨hFix,c,_hcp,_hc0,hSigned⟩ :=
    exists_original_circle_signed_square_normal_form ψ w μ hμ hdim X hX p hcrit
  unfold OriginalCircleSignedNormalForm at hSigned
  obtain ⟨_hQ,_hB,_hNS,_hI,_hJ,hN,hP,e,hps,he0,_hs,_hc,_hci,heq,_hCrit⟩ := hSigned
  exact ⟨_,_,hN,hP,fun A hA hpA =>
    actual_native_signed_chart_box_level_topology (fun q : M => μ q X) p e hps he0 heq hN hP A hA hpA⟩

/-- On the exact original critical-valued level, actual arbitrarily
small open neighborhoods have honest path-connected relative fibers. -/
theorem original_circle_critical_value_has_local_pathconnected_slice
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hcrit : p ∈ momentCriticalSet (E := E) μ X)
    (A : Set M) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ A ∧
      IsPathConnected (W ∩ (fun q : M => μ q X) ⁻¹' {μ p X}) := by
  obtain ⟨_n,_m,_hn,_hm,h⟩ :=
    exists_original_circle_critical_box_level_topology ψ w μ hμ hdim X hX p hcrit
  obtain ⟨W,hW,hpW,hWA,δ,hδ,hδ'⟩ := h A hA hpA
  have hs := (hδ' (μ p X) (by simpa only [sub_self,abs_zero] using hδ)).1
  rcases hs with he | hp
  · have hp' : p ∈ W ∩ (fun q : M => μ q X) ⁻¹' {μ p X} := ⟨hpW,rfl⟩
    rw [he] at hp'
    exact False.elim hp'
  · exact ⟨W,hW,hpW,hWA,hp⟩

#print axioms exists_original_circle_critical_box_level_topology
#print axioms original_circle_critical_value_has_local_pathconnected_slice
end CannasHarness.Smooth.Ch27CriticalSlices

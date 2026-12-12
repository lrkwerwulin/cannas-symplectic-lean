import CannasHarness.Chapter30ActualOriginalLiteralLevelTripleOverlap
import CannasHarness.Chapter30ActualOriginalRegularAmbientLevelIsotropy

/-! Original local finite slice window: chart overlap lifts have
the actual product cocycle on strict triple domains, along with
their actual quotient representatives and signed local tensors.
This is not a cross-window or global orbifold assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualFiniteLevelSliceAction Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualOneLinearOrbitChart Ch30ActualSameWindowIsotropyOverlap

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem exists_actual_original_regular_literal_level_triple_overlap
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p,
      letI := actualBookRegularSliceAction ψ p A
      ∃ (V : Opens A.slice) (hV : ∀ (a : ψ.stabilizer p) x,a•x∈V ↔ x∈V),
        letI := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
        ∃ (W : Opens V) (hW : ∀ (a : ψ.stabilizer p) (x : V),a•x∈W ↔ x∈W),
          ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)),
            letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
            letI := actualRestrictedSliceAction (ψ.stabilizer p) (W:Set V) hW
            let O : Opens M := ⟨_,hO⟩
            let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
            let s : W→M := fun x=>A.inclusion x.val.val
            ψ.orbit p⊆(O:Set M) ∧
            (letI := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
             IsQuotientCoveringMap Q (ψ.stabilizer p)) ∧
            IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IS ∞ Q ∧
            ∀ c : TD,ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelOneChartLinearModel (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form ∧
              ActualOriginalLiteralLevelWithinWindowOverlap (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form ∧
              ActualOriginalLiteralLevelWithinWindowTripleOverlap (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,V,hV,W,hW,hO,hOrb,hCov,hQ,hForm⟩ :=
    exists_actual_original_finite_stabilizer_regular_level_action (n:=n) ψ w hω μ hμ p hR hmul
  letI := actualBookRegularSliceAction ψ p A
  letI := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  letI := actualRestrictedSliceAction (ψ.stabilizer p) (W:Set V) hW
  let O : Opens M := ⟨_,hO⟩
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
  let s : W→M := fun x=>A.inclusion x.val.val
  have hPhase : (Subtype.val : O→M)∘Q=fun t : G×W=>ψ.action t.1 (s t.2) := rfl
  refine ⟨A,V,hV,W,hW,hO,hOrb,hCov,hQ,fun c=>?_⟩
  have hOld := actual_original_finite_image_level_orbit_quotient ψ w μ hμ O s (ψ.stabilizer p) Q hPhase hCov c
  have hPatch := actual_original_finite_image_level_isotropy_patches ψ μ O s (ψ.stabilizer p) Q c hCov hOld
  exact ⟨hPatch,actual_original_literal_level_ambient_isotropy ψ μ O s (ψ.stabilizer p) Q c hPhase hCov hPatch,
    actual_original_literal_level_one_chart_linear_model ψ μ O s (ψ.stabilizer p) Q c w.form hOld (hForm c),
    actual_original_literal_level_within_window_overlap ψ μ O s (ψ.stabilizer p) Q c w.form hOld (hForm c),
    actual_original_literal_level_within_window_triple_overlap ψ μ O s (ψ.stabilizer p) Q c w.form hOld (hForm c)⟩

#print axioms exists_actual_original_regular_literal_level_triple_overlap
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle

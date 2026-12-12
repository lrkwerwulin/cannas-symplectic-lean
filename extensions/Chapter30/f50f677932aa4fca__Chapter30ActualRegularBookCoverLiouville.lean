import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure
import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow

/-! The original regular Hamiltonian action gives a true finite
native cover over an actual open orbit window and an actual
Liouville measure on that same covering of the signed pullback.
The moment pushforward then scales by the literal cardinality of
the stabilizer. Neither the cover nor its upstairs measure or
density is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville
open Ch30ActualNativeOrbitWindow Ch30FiniteStabilizerChart Ch30FiniteCoverVolume
open CannasHarness

variable {n : ℕ} {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- The original object's actual (not comparison-model) regular
orbit neighborhood, with its canonical signed pullback form and
constructively verified Liouville degree factor. -/
theorem exists_actual_book_regular_cover_signed_Liouville
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    letI : MeasurableSpace TD := borel TD
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p) (V : Opens A.slice)
      (W : Opens V),
      ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)),
        letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
        letI : MeasurableSpace (G×W) := borel (G×W)
        let O : Opens M := ⟨_,hO⟩
        letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
        let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
        ψ.orbit p⊆(O:Set M) ∧ IsCoveringMap Q ∧
        ∃ hQ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IE ∞ Q,
          letI := actualCoverAdaptedChartedSpace (E:=ES) ((ID).prod 𝓘(ℝ,A.normal)) Q hQ
          letI : IsManifold IE ∞ (G×W) := actual_cover_adapted_isManifold _ Q hQ
          let wO := actual_dh_original_open_symplectic (n:=n) w O
          let wUp := actualCoverAdaptedSignedPullback (n:=n) ((ID).prod 𝓘(ℝ,A.normal)) Q hQ wO
          ∃ ηUp : LiouvilleMeasure wUp,
            wUp.form=Form.pullback (E:=ES) (F:=ES) ((Subtype.val : O→M) ∘ Q) w.form ∧
            Measure.map ((Subtype.val : O→M) ∘ Q) ηUp.measure=
              (Fintype.card (ψ.stabilizer p):ℝ≥0∞) • η.measure.restrict O ∧
            Measure.map (μ ∘ (Subtype.val : O→M) ∘ Q) ηUp.measure=
              (Fintype.card (ψ.stabilizer p):ℝ≥0∞) • Measure.map μ (η.measure.restrict O) := by
  letI := actualBookRegularAction ψ
  letI : MeasurableSpace TD := borel TD
  letI : BorelSpace TD := ⟨rfl⟩
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ w μ hμ p hR hmul
  letI aS := actualBookRegularSliceAction ψ p A
  letI : SMul (ψ.stabilizer p) A.slice := aS.toSMul
  obtain ⟨V,hV,_,W,hW,hO,_,hOrb,hCov,hLoc⟩ := hA
  letI aV := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
  letI : SMul (ψ.stabilizer p) V := aV.toSMul
  letI aD := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
  letI : SMul (ψ.stabilizer p) (G×W) := aD.toSMul
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact D G
  letI : ProperSpace A.normal := FiniteDimensional.proper ℝ _
  letI : LindelofSpace (G×W) := inferInstance
  letI : MeasurableSpace (G×W) := borel (G×W)
  letI : BorelSpace (G×W) := ⟨rfl⟩
  let O : Opens M := ⟨_,hO⟩
  letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
  letI : LindelofSpace O := inferInstance
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
  have hSub : ψ.orbit p⊆(O:Set M) := by
    rintro _ ⟨g,rfl⟩
    have h := hOrb g
    rw [A.inclusion_origin] at h
    exact h
  exact ⟨A,V,W,hO,hSub,hCov.isCoveringMap,hLoc,
    exists_actual_original_open_cover_signed_Liouville (n:=n) ((ID).prod 𝓘(ℝ,A.normal))
      w η O Q hLoc hCov μ hμ.smooth.continuous.measurable⟩

#print axioms exists_actual_book_regular_cover_signed_Liouville
end CannasHarness.Smooth.Ch30ActualCoverLiouville

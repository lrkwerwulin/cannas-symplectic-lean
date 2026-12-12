import CannasHarness.Chapter30ActualIndependentPhaseCoverDensity
import CannasHarness.Chapter30ActualRegularBookCoverLiouville

/-! The actual finite-isotropy book orbit window has an independently
constructed upstairs DH density. Only after that construction is the
real degree normalization used to transport it downstairs. This is a
measurable ENNReal density, not a reduced-volume or polynomial formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open Ch30ActualCoverLiouville Ch30ActualNativeOrbitWindow Ch30FiniteStabilizerChart Ch30FiniteCoverVolume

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

theorem exists_actual_book_regular_orbit_window_independent_DH_density
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    [MeasurableSpace TD] [BorelSpace TD] (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    letI := actualBookRegularAction ψ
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
          let wUp := actualCoverAdaptedSignedPullback (n:=n) ((ID).prod 𝓘(ℝ,A.normal)) Q hQ
            (actual_dh_original_open_symplectic (n:=n) w O)
          ∃ (ηUp : LiouvilleMeasure wUp) (ρ : TD→ℝ≥0∞),
            wUp.form=Form.pullback (E:=ES) (F:=ES) ((Subtype.val : O→M) ∘ Q) w.form ∧
            Measurable ρ ∧
            Measure.map (μ ∘ (Subtype.val : O→M) ∘ Q) ηUp.measure=ν.withDensity ρ ∧
            Measure.map μ (η.measure.restrict O)=
              ν.withDensity ((Fintype.card (ψ.stabilizer p):ℝ≥0∞)⁻¹ • ρ) := by
  borelize TD
  letI := actualBookRegularAction ψ
  obtain ⟨A,V,W,hO,hOrb,hCov,hQ,ηUp,hForm,_,hMass⟩ :=
    exists_actual_book_regular_cover_signed_Liouville (n:=n) ψ w η μ hμ p hR hmul
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  letI : MeasurableSpace (G×W) := borel (G×W)
  letI : BorelSpace (G×W) := ⟨rfl⟩
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact D G
  letI : ProperSpace A.normal := FiniteDimensional.proper ℝ _
  letI : SecondCountableTopology (G×W) := inferInstance
  let O : Opens M := ⟨_,hO⟩
  letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
  let s : W→M := fun x=>A.inclusion x.val.val
  have hPhase : (Subtype.val : O→M) ∘ Q=fun t : G×W=>ψ.action t.1 (s t.2) := rfl
  -- This theorem uses only the upstairs native Liouville verification and actual full rank.
  -- In particular hMass has not been applied to obtain ρ or hUp.
  obtain ⟨ρ,hρ,hUp⟩ :=
    actual_adapted_phase_cover_independent_density (n:=n) ψ w μ hμ hmul O s Q hQ hPhase ν ηUp
  let d : ℝ≥0∞ := Fintype.card (ψ.stabilizer p)
  have h0 : d≠0 := by
    change (Fintype.card (ψ.stabilizer p):ℝ≥0∞)≠0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTop : d≠(∞:ℝ≥0∞) := ENNReal.natCast_ne_top _
  let m := Measure.map μ (η.measure.restrict O)
  have hEq : ν.withDensity ρ=d • m := hUp.symm.trans hMass
  have hDown : m=ν.withDensity (d⁻¹ • ρ) := by
    calc
      m = d⁻¹ • (d • m) := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 hTop, one_smul]
      _ = d⁻¹ • ν.withDensity ρ := by rw [hEq]
      _ = _ := (withDensity_smul d⁻¹ hρ).symm
  exact ⟨A,V,W,hO,hOrb,hCov,hQ,ηUp,ρ,hForm,hρ,hUp,hDown⟩

#print axioms exists_actual_book_regular_orbit_window_independent_DH_density
end CannasHarness.Smooth.Ch30IndependentUpstairsDensity

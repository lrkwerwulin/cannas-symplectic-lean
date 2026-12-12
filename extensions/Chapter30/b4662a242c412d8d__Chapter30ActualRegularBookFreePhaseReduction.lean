import CannasHarness.Chapter30ActualNativeFreePhaseReductionData
import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow

/-! On a genuine original regular finite-stabilizer orbit footprint,
the actual phase cover carries a free native Hamiltonian action.
Its genuine moment levels have their actual inherited topology and
the true orbit quotient by that free action is the literal slice level.
No smooth reduced two-form, coarea or volume formula is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open Ch30ActualCoverLiouville Ch30FiniteCoverVolume
open Ch30ActualNativeOrbitWindow Ch30FiniteStabilizerChart

variable {n : ℕ} {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- Book input contains no supplied cover, upstairs action, slice
submersion, quotient charts, or comparison symplectic form. -/
theorem exists_actual_book_regular_free_phase_reduction
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p) (V : Opens A.slice)
      (W : Opens V),
      ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)),
        letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
        let O : Opens M := ⟨_,hO⟩
        letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
        let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
        ψ.orbit p⊆(O:Set M) ∧ IsCoveringMap Q ∧
        ∃ hQ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IE ∞ Q,
          ActualNativeFreePhaseReductionData (n:=n) ψ w μ hmul O
            (fun x : W=>A.inclusion x.val.val) Q hQ := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ w μ hμ p hR hmul
  letI aS := actualBookRegularSliceAction ψ p A
  letI : SMul (ψ.stabilizer p) A.slice := aS.toSMul
  obtain ⟨V,hV,_,W,hW,hO,_,hOrb,hCov,hQ⟩ := hA
  letI aV := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
  letI : SMul (ψ.stabilizer p) V := aV.toSMul
  letI aD := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
  letI : SMul (ψ.stabilizer p) (G×W) := aD.toSMul
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  let O : Opens M := ⟨_,hO⟩
  letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
  let j : O→M := Subtype.val
  let F := j∘Q
  let s : W→M := fun x=>A.inclusion x.val.val
  have hSub : ψ.orbit p⊆(O:Set M) := by
    rintro _ ⟨a,rfl⟩
    have h := hOrb a
    rw [A.inclusion_origin] at h
    exact h
  have hPhase : F=fun t : G×W=>ψ.action t.1 (s t.2) := rfl
  have hD : ActualNativeFreePhaseReductionData (n:=n) ψ w μ hmul O s Q hQ :=
    actual_native_free_phase_reduction_data ψ w hω μ hμ hmul O s Q hQ hPhase
  exact ⟨A,V,W,hO,hSub,hCov.isCoveringMap,hQ,hD⟩

#print axioms exists_actual_book_regular_free_phase_reduction
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction

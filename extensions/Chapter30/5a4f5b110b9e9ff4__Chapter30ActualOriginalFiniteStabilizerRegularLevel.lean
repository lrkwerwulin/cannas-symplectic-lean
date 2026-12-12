import CannasHarness.Chapter30ActualOriginalWindowFiniteLevelAction
import CannasHarness.Chapter30ActualOriginalPhaseSliceActionPreservesForm

/-! Start from the literal finite stabilizer of the original
Hamiltonian regular point. Use its actual equivariant native
window and genuine restricted slice action to obtain native
level diffeomorphisms which preserve the same signed slice form.
No smooth or orbifold quotient is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3950000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow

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

theorem exists_actual_original_finite_stabilizer_regular_level_action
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
            ∀ c : TD,ActualNativeLevelSlicePreservingForm
              (H:=ψ.stabilizer p) (K:=Ch30ActualSliceLevelAtlas.ActualStandardLevelCoordinates A.normal TD)
              (μ∘s) c s w.form := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ w μ hμ p hR hmul
  letI := actualBookRegularSliceAction ψ p A
  obtain ⟨V,hV,_,W,hW,hO,_,hOrb,hCov,hQ⟩ := hA
  have hS (a : ψ.stabilizer p) : ContMDiff IS IS ∞ (fun x : M=>a.val•x) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  letI := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  letI := actualRestrictedSliceAction (ψ.stabilizer p) (W:Set V) hW
  letI : IsManifold 𝓘(ℝ,A.normal) ∞ W := inferInstance
  let O : Opens M := ⟨_,hO⟩
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
  let s : W→M := fun x=>A.inclusion x.val.val
  obtain ⟨hSm,hEq⟩ := actual_original_window_finite_slice_action_data A hS V hV W hW
  have hPhase : (Subtype.val : O→M)∘Q=fun t : G×W=>ψ.action t.1 (s t.2) := rfl
  have hSub : ψ.orbit p⊆(O:Set M) := by
    rintro _ ⟨g,rfl⟩
    have h := hOrb g
    rw [A.inclusion_origin] at h
    exact h
  refine ⟨A,V,hV,W,hW,hO,hSub,hCov,hQ,fun c=>?_⟩
  exact actual_original_phase_slice_action_preserves_form (n:=n) ψ w hω μ hμ hmul O s Q hQ hPhase
    (ψ.stabilizer p) hSm hEq c

#print axioms exists_actual_original_finite_stabilizer_regular_level_action
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction

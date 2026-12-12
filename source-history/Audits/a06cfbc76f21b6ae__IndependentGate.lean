import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasActualNativeFiniteWindowAudit

section Restrictions
variable {E F X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace M] [ChartedSpace F M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem raw_local_diff_lifts_to_its_literal_original_open_image
    (g : X→M) (O : Opens M) (hg : ∀ x,g x∈O)
    (h : IsLocalDiffeomorph IE IF ∞ g) :
    IsLocalDiffeomorph IE IF ∞ (fun x : X => (⟨g x,hg x⟩ : O)) :=
  actual_native_local_diff_lift_open_target IE O _ h
end Restrictions

section Original
variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem raw_original_regular_Finite_native_and_covering_same_projection
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p) (V : Opens A.slice)
      (W : Opens V),
      ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)),
        letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
        let O : Opens M := ⟨_,hO⟩
        letI : ChartedSpace E O := TopologicalSpace.Opens.instChartedSpace (H:=E) O
        let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
        ψ.orbit p⊆(O:Set M) ∧
        IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IE ∞ Q ∧ IsCoveringMap Q ∧
        (∀ y : O,Nonempty ((Q ⁻¹' {y}) ≃ ψ.stabilizer p)) := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ w μ hμ p hR hmul
  letI aS := actualBookRegularSliceAction ψ p A
  letI : SMul (ψ.stabilizer p) A.slice := aS.toSMul
  obtain ⟨V,hV,_,W,hW,hO,_,hOrb,hCov,hLoc⟩ := hA
  letI aV := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
  letI : SMul (ψ.stabilizer p) V := aV.toSMul
  letI aD := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
  letI : SMul (ψ.stabilizer p) (G×W) := aD.toSMul
  refine ⟨A,V,W,hO,?_,hLoc,hCov.isCoveringMap,?_⟩
  · rintro _ ⟨g,rfl⟩
    have h := hOrb g
    rw [A.inclusion_origin] at h
    exact h
  · intro y
    obtain ⟨u,hu⟩ := hCov.toIsQuotientMap.surjective y
    exact ⟨hCov.fiberEquivGroup ⟨u,hu⟩⟩
end Original

#print axioms raw_local_diff_lifts_to_its_literal_original_open_image
#print axioms raw_original_regular_Finite_native_and_covering_same_projection
end CannasActualNativeFiniteWindowAudit

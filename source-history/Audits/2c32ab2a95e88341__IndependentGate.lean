import CannasHarness.Chapter30ActualRegularBookFreePhaseReduction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open CannasHarness.Smooth.Ch30ActualCoverLiouville
open CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasActualFreePhaseReductionAudit

section PureQuotient
variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

theorem raw_true_phase_level_orbit_quotient_uses_literally_second_coordinate
    (f : G×X→Y) (m : X→Y) (h : f=m∘(Prod.snd : G×X→X)) (z : Y)
    (p : ActualPhaseMomentLevel f z) :
    letI := actualPhaseLevelMulAction f m h z
    letI : Setoid (ActualPhaseMomentLevel f z) := MulAction.orbitRel G _
    ∃ Q : ActualPhaseLevelOrbitQuotient f m h z ≃ₜ ActualSliceMomentLevel m z,
      (Q (Quotient.mk' p)).val=p.val.2 := by
  letI := actualPhaseLevelMulAction f m h z
  letI : Setoid (ActualPhaseMomentLevel f z) := MulAction.orbitRel G _
  exact ⟨actualPhaseLevelOrbitQuotientHomeomorph f m h z,
    congrArg Subtype.val (actual_phase_level_quotient_homeomorph_on_point f m h z p)⟩
end PureQuotient

section Hamiltonian
variable {n : ℕ} {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace B X]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)

theorem raw_original_signed_cover_has_actual_free_action_and_factors
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (hP : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq
      (actual_dh_original_open_symplectic (n:=n) w O)
    ∃ Ψ : SmoothAction D G ES (G×X),
      (∀ (a : G) (p : G×X), Ψ.action a p=(a*p.1,p.2)) ∧
      Ψ.IsFree ∧ IsMomentMap Ψ wUp (μ∘(Subtype.val : O→M)∘q) ∧
      (∀ (g : G) (x : X),μ (q (g,x)).val=μ (s x)) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  obtain ⟨hFree,_,_,_,hHam,hFact⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O s q hq hP
  exact ⟨actualPhaseCoverSmoothAction hmul q hq,fun _ _=>rfl,hFree,hHam,
    fun g x=>congrFun hFact (g,x)⟩
end Hamiltonian

section Book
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

theorem raw_actual_book_regular_window_gives_true_quotient_on_literal_levels
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    ∃ O : Opens M,ψ.orbit p⊆(O:Set M) ∧
      ∃ (X : Type) (T : TopologicalSpace X),
        letI := T
        ∃ (q : G×X→O) (m : X→TD), IsCoveringMap q ∧
          ∃ h : μ∘(Subtype.val : O→M)∘q=m∘(Prod.snd : G×X→X),
            ∀ c : TD, Nonempty
              (ActualPhaseLevelOrbitQuotient (μ∘(Subtype.val : O→M)∘q) m h c ≃ₜ ActualSliceMomentLevel m c) := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,V,W,hO,hOrb,hCov,_hq,hD⟩ :=
    exists_actual_book_regular_free_phase_reduction (n:=n) ψ w hω μ hμ p hR hmul
  obtain ⟨_,_,_,_,_,_,_,hFact,hLev⟩ := hD
  let O : Opens M := ⟨actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V),hO⟩
  let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
  exact ⟨O,hOrb,W,inferInstance,Q,fun x=>μ (A.inclusion x.val.val),hCov,hFact,hLev⟩
end Book

#print axioms raw_true_phase_level_orbit_quotient_uses_literally_second_coordinate
#print axioms raw_original_signed_cover_has_actual_free_action_and_factors
#print axioms raw_actual_book_regular_window_gives_true_quotient_on_literal_levels
end CannasActualFreePhaseReductionAudit

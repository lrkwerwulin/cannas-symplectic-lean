import CannasHarness.Chapter30ActualPhaseProductLevelTensorIdentity
import CannasHarness.Chapter30ActualOriginalPhaseProductLevelPullback
import CannasHarness.Chapter30ActualOriginalPhaseSliceSymplecticForm

/-! Full native two-form equality on the whole actual product regular
level in the original local signed phase cover. No global quotient
smooth structure, coarea identity, or volume formula is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3550000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualSliceReducedForm Ch30FiniteCoverVolume

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IKS" => 𝓘(ℝ,KS)

theorem actual_original_signed_phase_product_level_form
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) (c : TD) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    let f := μ∘(Subtype.val : O→M)∘q
    let m := μ∘s
    ∃ (hHam : IsMomentMap Ψ wUp f) (A : ChartedSpace KS (ActualNativeFixedLevel m c)),
      letI := A
      ∃ hA : IsManifold IKS ∞ (ActualNativeFixedLevel m c),
        letI := hA
        letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
        ∃ β : SymplecticForm KS (ActualNativeFixedLevel m c),
          β.form=Form.pullback (E:=KS) (s∘(Subtype.val : ActualNativeFixedLevel m c→X)) w.form ∧
          ActualNativePhaseSliceRepresentativeComparison (B:=B) Ψ wUp f hHam m c β.form ∧
          Form.pullback (E:=D×KS) (fun t : G×ActualNativeFixedLevel m c=>ψ.action t.1 (s t.2.val)) w.form =
            Form.pullback (E:=D×KS) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) β.form := by
  let j : O→M := Subtype.val
  let F := j∘q
  have hj : IsLocalDiffeomorph IS IS ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IP IS ∞ F := fun y=>(hq y).comp IS M (hj (q y))
  obtain ⟨hm,hRank⟩ := actual_native_phase_slice_moment_submersion ψ w μ hμ hmul s F hF hPhase
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let f := μ∘F
  let m := μ∘s
  obtain ⟨_,_,_,hPres,hHam,hFact⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O s q hq hPhase
  let hR (x : ActualNativeFixedLevel m c) := hRank x.val
  let hDim := actual_native_fixed_level_standard_finrank m c hR
  let A := actualNativeFixedLevelChartedSpace m hm c hR hDim
  letI := A
  let hA : IsManifold IKS ∞ (ActualNativeFixedLevel m c) :=
    actual_native_fixed_level_isManifold m hm c hR hDim
  letI := hA
  letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
  have hi := actual_native_fixed_level_inclusion_smooth m hm c hR hDim
  obtain ⟨β,hβ,hEq⟩ := actual_canonical_phase_slice_reduced_form hmul q hq f m c hm hFact hR wUp hHam
  have hOriginal := actual_original_phase_slice_unit_pullback_eq ψ w O s q hq hPhase m c hi
  have hProd := actual_phase_product_level_native_tensor_pullback hmul q hq f m c hFact hi wUp hHam hPres
  have hPhysical := actual_original_phase_product_level_signed_cover_pullback ψ w O s q hq hPhase m c hi
  exact ⟨hHam,A,hA,β,hβ.trans hOriginal,hEq,hPhysical.trans (hProd.trans
    (congrArg (fun η : Form KS (ActualNativeFixedLevel m c) 2=>
      Form.pullback (E:=D×KS) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) η) hβ.symm))⟩

#print axioms actual_original_signed_phase_product_level_form
end CannasHarness.Smooth.Ch30ActualProductLevelForm

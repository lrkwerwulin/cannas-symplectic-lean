import CannasHarness.Chapter30ActualCrossWindowTripleDeckDiscrepancy
import CannasHarness.Chapter30ActualCrossWindowLocalSymplecticOverlap

/-! Three original phase windows and three actual original G
translations give the centered genuine local triple comparison.
For the product label the uncorrected germs agree. For any other
label the true target deck action gives the explicit correction;
even individually ineffective elements are kept. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas

variable {G D B₁ B₂ B₃ X₁ X₂ X₃ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂]
  [NormedAddCommGroup B₃] [NormedSpace ℝ B₃] [FiniteDimensional ℝ B₃]
  [TopologicalSpace X₃] [ChartedSpace B₃ X₃] [IsManifold 𝓘(ℝ,B₃) ∞ X₃]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "K₃S" => ActualStandardLevelCoordinates B₃ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)
local notation "IK₃" => 𝓘(ℝ,K₃S)

theorem exists_actual_original_three_window_phase_overlap
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hη : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (W₃ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₃ X₃)
    (H : Subgroup G) [MulAction H X₃] (hCov₃ : W₃.DeckCover H)
    (hS₃ : ∀ k : H,ContMDiff 𝓘(ℝ,B₃) 𝓘(ℝ,B₃) ∞ (fun x : X₃=>k•x))
    (c : TD) (x₁ : W₁.Level μ c) (x₂ : W₂.Level μ c) (x₃ : W₃.Level μ c)
    (g₁₂ g₂₃ g₁₃ : G)
    (h₁₂ : ψ.action g₁₂ (W₁.levelAnchor μ c x₁)=W₂.levelAnchor μ c x₂)
    (h₂₃ : ψ.action g₂₃ (W₂.levelAnchor μ c x₂)=W₃.levelAnchor μ c x₃)
    (h₁₃ : ψ.action g₁₃ (W₁.levelAnchor μ c x₁)=W₃.levelAnchor μ c x₃) :
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI := W₃.levelChart μ c hμ hmul
    letI := W₃.deckLevelAction H μ hμ c hCov₃
    ∃ (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
          ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g₁₂ x₁ x₂)
      (B : ActualCrossWindowPhaseLift (K₁:=K₂S) (K₂:=K₃S)
          ψ (W₂.levelAnchor μ c) (W₃.levelAnchor μ c) g₂₃ x₂ x₃)
      (C : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₃S)
          ψ (W₁.levelAnchor μ c) (W₃.levelAnchor μ c) g₁₃ x₁ x₃),
      IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift ∧
      IsLocalDiffeomorph IK₂ IK₃ ∞ B.lift ∧
      IsLocalDiffeomorph IK₁ IK₃ ∞ C.lift ∧
      IsLocalDiffeomorph IK₁ IK₃ ∞ (actualCrossWindowTripleLift A B C) ∧
      (g₁₃=g₂₃*g₁₂ → ActualCrossWindowTripleGermComparison A B C id) ∧
      ∃ d : H,
        (d:G)=actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃ ∧
        (d:G)∈ψ.stabilizer (W₃.levelAnchor μ c x₃) ∧
        d•x₃=x₃ ∧ g₁₃=(d:G)*(g₂₃*g₁₂) ∧
        ((d:G)=1 ↔ g₁₃=g₂₃*g₁₂) ∧
        ContMDiff IK₃ IK₃ ∞ (fun x : W₃.Level μ c=>d•x) ∧
        ActualCrossWindowTripleGermComparison A B C (fun z=>d•z) := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI := W₃.levelChart μ c hμ hmul
  letI := W₃.deckLevelAction H μ hμ c hCov₃
  obtain ⟨A,hA,_,_⟩ := exists_actual_cross_window_literal_symplectic_overlap
    hη μ hμ hmul W₁ W₂ c x₁ x₂ g₁₂ h₁₂
  obtain ⟨B,hB,_,_⟩ := exists_actual_cross_window_literal_symplectic_overlap
    hη μ hμ hmul W₂ W₃ c x₂ x₃ g₂₃ h₂₃
  obtain ⟨C,hC,_,_⟩ := exists_actual_cross_window_literal_symplectic_overlap
    hη μ hμ hmul W₁ W₃ c x₁ x₃ g₁₃ h₁₃
  obtain ⟨P,hP,hInj⟩ := W₃.levelProductAnchor_locally_inj μ c x₃
  have hExact (hg : g₁₃=g₂₃*g₁₂) : ActualCrossWindowTripleGermComparison A B C id :=
    actual_cross_window_triple_germ_compare_product_label A B C hmul hg P hP hInj
  obtain ⟨d,hd,hdStab,hdFix,hProd,hIdentity⟩ := W₃.exists_original_deck_discrepancy
    H hCov₃ μ hμ c (W₁.levelAnchor μ c x₁) (W₂.levelAnchor μ c x₂) x₃
    g₁₂ g₂₃ g₁₃ h₁₂ h₂₃ h₁₃
  have hSd := W₃.deckLevel_smooth H μ hμ c hCov₃ hmul hS₃ d
  have hAnchor := W₃.deck_level_anchor_equivariant H μ hμ c hCov₃ d
  have hCompare := actual_cross_window_triple_germ_compare_with_target_translation A B C
    hmul (d:G) (fun z=>d•z) hSd.continuous hdFix hAnchor hProd P hP hInj
  exact ⟨A,B,C,hA,hB,hC,actual_cross_window_triple_lift_localDiffeomorph A B C hA hB,hExact,
    d,hd,hdStab,hdFix,hProd,hIdentity,hSd,hCompare⟩

#print axioms exists_actual_original_three_window_phase_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow

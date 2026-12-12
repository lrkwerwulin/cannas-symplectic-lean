import CannasHarness.Chapter30ActualOriginalThreeWindowPhaseOverlap

/-! Independent literal three-window audit. Original open images,
original phase maps, actual original translations, original
third deck cover. Nothing is assumed about the transitions or
germs. Check composition as an actual centered local germ and
retain the literal correction even when its action is ineffective. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentThreeWindows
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
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "K₃S" => ActualStandardLevelCoordinates B₃ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₃" => 𝓘(ℝ,K₃S)

theorem raw_actual_three_original_windows_centered_phase_germ
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hη : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ O₃ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M) (s₃ : X₃→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂) (q₃ : G×X₃→O₃)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hQ₃ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₃)) IS ∞ q₃)
    (hE₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hE₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (hE₃ : (Subtype.val : O₃→M)∘q₃=fun t=>ψ.action t.1 (s₃ t.2))
    (H : Subgroup G) [MulAction H X₃]
    (hCov : letI := actualDiagonalSliceAction (S:=X₃) H; IsQuotientCoveringMap q₃ H)
    (hS : ∀ k : H,ContMDiff 𝓘(ℝ,B₃) 𝓘(ℝ,B₃) ∞ (fun x : X₃=>k•x))
    (c : TD) (x₁ : ActualNativeFixedLevel (μ∘s₁) c) (x₂ : ActualNativeFixedLevel (μ∘s₂) c)
    (x₃ : ActualNativeFixedLevel (μ∘s₃) c) (g₁₂ g₂₃ g₁₃ : G)
    (h₁₂ : ψ.action g₁₂ (s₁ x₁.val)=s₂ x₂.val) (h₂₃ : ψ.action g₂₃ (s₂ x₂.val)=s₃ x₃.val)
    (h₁₃ : ψ.action g₁₃ (s₁ x₁.val)=s₃ x₃.val) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
    let W₃ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₃ X₃ := ⟨O₃,s₃,q₃,hQ₃,hE₃⟩
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI := W₃.levelChart μ c hμ hmul
    letI := W₃.deckLevelAction H μ hμ c hCov
    ∃ (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
          ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g₁₂ x₁ x₂)
      (B : ActualCrossWindowPhaseLift (K₁:=K₂S) (K₂:=K₃S)
          ψ (W₂.levelAnchor μ c) (W₃.levelAnchor μ c) g₂₃ x₂ x₃)
      (C : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₃S)
          ψ (W₁.levelAnchor μ c) (W₃.levelAnchor μ c) g₁₃ x₁ x₃),
      let p := actualCrossWindowTripleCenter A B C
      let f := fun z : actualCrossWindowTripleDomain A B C=>
        (C.phase (actualCrossWindowTripleDirect A B C z),C.lift (actualCrossWindowTripleDirect A B C z))
      actualCrossWindowTriplePhase A B C p=1 ∧
      IsLocalDiffeomorph IK₁ IK₃ ∞ (actualCrossWindowTripleLift A B C) ∧
      (g₁₃=g₂₃*g₁₂ → f=ᶠ[𝓝 p](fun z=> (actualCrossWindowTriplePhase A B C z,actualCrossWindowTripleLift A B C z))) ∧
      ∃ d : H,(d:G)=g₁₃*(g₂₃*g₁₂)⁻¹ ∧ (d:G)∈ψ.stabilizer (s₃ x₃.val) ∧
        d•x₃=x₃ ∧ (g₁₃≠g₂₃*g₁₂ → (d:G)≠1) ∧
        f=ᶠ[𝓝 p](fun z=> (actualCrossWindowTriplePhase A B C z,d•actualCrossWindowTripleLift A B C z)) := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
  let W₃ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₃ X₃ := ⟨O₃,s₃,q₃,hQ₃,hE₃⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI := W₃.levelChart μ c hμ hmul
  letI := W₃.deckLevelAction H μ hμ c hCov
  obtain ⟨A,B,C,_,_,_,hD,hMatch,d,hd,hStab,hFix,_,hId,_,hCorr⟩ :=
    exists_actual_original_three_window_phase_overlap hη μ hμ hmul W₁ W₂ W₃ H hCov hS c
      x₁ x₂ x₃ g₁₂ g₂₃ g₁₃ h₁₂ h₂₃ h₁₃
  exact ⟨A,B,C,actual_cross_window_triple_phase_center A B C,hD,
    fun h=>actual_cross_window_triple_germ_eventuallyEq A B C id (hMatch h),
    d,hd,hStab,hFix,fun h hd₀=>h (hId.mp hd₀),
    actual_cross_window_triple_germ_eventuallyEq A B C (fun z=>d•z) hCorr⟩

#print axioms raw_actual_three_original_windows_centered_phase_germ
#print axioms exists_actual_original_three_window_phase_overlap
#print axioms actual_cross_window_triple_germ_eventuallyEq
end CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentThreeWindows

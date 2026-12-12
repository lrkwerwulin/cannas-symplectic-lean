import CannasHarness.Chapter30ActualOriginalCrossWindowOpenQuotientOverlap

/-! Independent literal audit: begin with raw original phase
maps and finite diagonal deck coverings. Re-extract the same
open actual original quotient and its representative equations,
and test the actual pullback on the two genuine invariant slice
opens. There is no supplied effective action or quotient form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentOpenQuotient
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient

variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁] [T2Space X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂] [T2Space X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD

theorem raw_actual_original_invariant_open_quotient_square
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hE₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hE₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : letI := actualDiagonalSliceAction (S:=X₁) H₁; IsQuotientCoveringMap q₁ H₁)
    (hC₂ : letI := actualDiagonalSliceAction (S:=X₂) H₂; IsQuotientCoveringMap q₂ H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s₁) c) (v : ActualNativeFixedLevel (μ∘s₂) c)
    (hSame : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩=
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ v.val,v.property⟩) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    Finite K ∧ ψ.stabilizer (s₂ v.val)=K ∧
    ∃ (h₁ : K≤H₁) (h₂ : K≤H₂),
      letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
      letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
      ∃ (g : G) (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
            ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v)
        (P : ActualCrossWindowInvariantOpenDiffeomorph (H:=K) A),
        letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
        letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
        ∃ (O : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
          (χ₁ : ActualNativeOrbitQuotient K P.source≃ₜO)
          (χ₂ : ActualNativeOrbitQuotient K P.target≃ₜO)
          (e : ActualNativeOrbitQuotient K P.source≃ₜActualNativeOrbitQuotient K P.target),
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩∈O ∧
          (O:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
            range (fun x : P.source=>actualOriginalLiteralFixedLevelOrbitClass μ hμ c
              ⟨s₁ x.val.val,x.val.property⟩) ∧
          (O:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
            range (fun y : P.target=>actualOriginalLiteralFixedLevelOrbitClass μ hμ c
              ⟨s₂ y.val.val,y.val.property⟩) ∧
          (∀ x : P.source,
            (χ₂ (e (actualNativeOrbitClass (G:=K) x))).val=
              actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ (P.diffeo x).val.val,(P.diffeo x).val.property⟩ ∧
            χ₂ (e (actualNativeOrbitClass (G:=K) x))=χ₁ (actualNativeOrbitClass (G:=K) x)) ∧
          (∀ y : P.target,e.symm (actualNativeOrbitClass (G:=K) y)=actualNativeOrbitClass (G:=K) (P.diffeo.symm y)) ∧
          Form.pullback (E:=K₁S) (P.diffeo : P.source→P.target)
              (Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
                (Form.pullback (E:=K₂S) (s₂∘(Subtype.val : W₂.Level μ c→X₂)) η.form)) =
            Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
              (Form.pullback (E:=K₁S) (s₁∘(Subtype.val : W₁.Level μ c→X₁)) η.form) := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  obtain ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,e,hu,hRange₁,hRange₂,_,hχ₂,hE,hInv,hComm,hForm⟩ :=
    exists_actual_original_cross_window_invariant_open_quotient_overlap hω μ hμ hmul W₁ W₂ H₁ H₂
      hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  refine ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,e,hu,hRange₁,hRange₂,fun x=>⟨?_,?_⟩,hInv,hForm⟩
  · rw [hE x]
    exact hχ₂ (P.diffeo x)
  · exact congrFun hComm (actualNativeOrbitClass (G:=K) x)

#print axioms raw_actual_original_invariant_open_quotient_square
#print axioms exists_actual_original_cross_window_invariant_open_quotient_overlap
#print axioms ActualNativeMomentWindow.originalOrbitAnchor_common_stabilizer_open_chart
end CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentOpenQuotient

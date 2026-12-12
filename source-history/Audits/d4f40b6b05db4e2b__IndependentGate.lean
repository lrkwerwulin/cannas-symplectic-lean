import CannasHarness.Chapter30ActualOriginalFiniteStabilizerRegularLevel

/-! Unpack the actual lift and its inverse, and the original
window theorem with the literal finite stabilizer, the same
physical pullback, and actual form-preserving level maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3550000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction.Raw
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas Ch30FiniteStabilizerChart
open Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow

section Lift
variable {H B F K X : Type*} [Group H] [MulAction H X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)

theorem raw_true_level_action_and_inverse
    (m : X→F) (hm : ContMDiff IB IF ∞ m) (c : F)
    (hRank : ∀ x : {x : X // m x=c},Surjective (mfderiv IB IF m x.val : B→L[ℝ]F))
    (hDim : ∀ _x : {x : X // m x=c},
      Module.finrank ℝ B=Module.finrank ℝ F+Module.finrank ℝ K)
    (hInv : ∀ (a : H) (x : X),m (a•x)=m x)
    (hSm : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x)) (a : H) :
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    ∃ T : Diffeomorph IK IK {x : X // m x=c} {x : X // m x=c} ∞,
      ∀ x : {x : X // m x=c},(T x).val=a•x.val ∧ (T.symm x).val=a⁻¹•x.val := by
  exact ⟨actualNativeFixedLevelActionDiffeomorph m hm c hRank hDim hInv hSm a,fun _=>⟨rfl,rfl⟩⟩

#print axioms raw_true_level_action_and_inverse
end Lift

section Unpack
variable {H K E X M Y : Type*} [Group H] [MulAction H X]
  [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IK" => 𝓘(ℝ,K)

theorem raw_same_form_and_literal_action_value
    (m : X→Y) (c : Y) (s : X→M) (η : Form E M 2)
    (hData : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) m c s η) :
    ∃ C : ChartedSpace K {x : X // m x=c},
      letI := C
      ∃ _hC : IsManifold IK ∞ {x : X // m x=c},
        ∃ β : Form K {x : X // m x=c} 2,
          β.IsSymplectic ∧ β=Form.pullback (E:=K) (s∘(Subtype.val : {x : X // m x=c}→X)) η ∧
          ∀ a : H,∃ T : Diffeomorph IK IK {x : X // m x=c} {x : X // m x=c} ∞,
            (∀ x : {x : X // m x=c},(T x).val=a•x.val) ∧ Form.pullback T β=β := by
  obtain ⟨hInv,C,hC,β,hβ,hAct⟩ := hData
  letI := C
  letI := actualNativeFixedLevelMulAction m c hInv
  refine ⟨C,hC,β.form,β.isSymplectic,hβ,fun a=>?_⟩
  obtain ⟨d,hd,hD⟩ := hAct a
  exact ⟨d,fun x=>congrArg (fun y : ActualNativeFixedLevel m c=>y.val) (congrFun hd x),hD⟩

#print axioms raw_same_form_and_literal_action_value
end Unpack

section Original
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

theorem raw_original_literal_finite_stabilizer_window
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
              (μ∘s) c s w.form :=
  exists_actual_original_finite_stabilizer_regular_level_action (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_literal_finite_stabilizer_window
end Original
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction.Raw

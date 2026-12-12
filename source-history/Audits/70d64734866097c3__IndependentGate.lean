import CannasHarness.Chapter30ActualOriginalRegularIsotropyLinearization

/-! Raw checks: a true separated source, actual center, exact
native derivative action on the linear target, and equivariance
of both maps in the independently supplied partial diffeomorphism.
Also test the literal level and the exact original regular input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization.Raw
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualLiteralImageLevelOrbitQuotient

section Linear
variable {H E L : Type*} [Group H] [Finite H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [T2Space L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [MulAction H L] [ContinuousConstSMul H L]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_true_separated_isotropy_native_partial_diffeomorph (x : L)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun y : L=>a.val•y)) :
    letI := actualNativeIsotropyJetAction x hs
    ∃ (U : ActualFiniteIsotropyNeighborhood H x) (C : PartialDiffeomorph IE IE L E ∞),
      C.source=(U.carrier:Set L) ∧ x∈C.source ∧ C x=0 ∧ (0:E)∈C.target ∧
      HasMFDerivAt IE IE C x (ContinuousLinearMap.id ℝ E) ∧
      (∀ (a : MulAction.stabilizer H x) (v : E),
        a•v=(mfderiv IE IE (fun y : L=>a.val•y) x : E→L[ℝ]E) v) ∧
      (∀ (a : MulAction.stabilizer H x) u,u∈C.source → a.val•u∈C.source ∧ C (a.val•u)=a•C u) ∧
      ∀ (a : MulAction.stabilizer H x) v,v∈C.target → a•v∈C.target ∧ C.symm (a•v)=a.val•C.symm v := by
  letI := actualNativeIsotropyJetAction x hs
  obtain ⟨D⟩ := exists_actual_separated_isotropy_linearization x hs
  have hx : x∈D.chart.source := D.source_eq.symm ▸ D.neighborhood.center_mem
  have hz : (0:E)∈D.chart.target := D.center_zero ▸ D.chart.map_source hx
  exact ⟨D.neighborhood,D.chart,D.source_eq,hx,D.center_zero,hz,D.center_jet,
    actual_native_isotropy_jet_is_derivative x hs,D.forwards,D.backwards⟩

#print axioms raw_true_separated_isotropy_native_partial_diffeomorph
end Linear

section Literal
variable {H K E X M V : Type*} [Group H] [Finite H] [MulAction H X]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IK" => 𝓘(ℝ,K)

theorem raw_true_literal_level_stabilizer_chart_with_original_form
    (m : X→V) (c : V) (s : X→M) (η : Form E M 2)
    (hL : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) m c s η) :
    ∃ (hInv : ∀ (a : H) (u : X),m (a•u)=m u)
      (A : ChartedSpace K (ActualNativeFixedLevel m c)),
      letI := A
      letI := actualNativeFixedLevelMulAction m c hInv
      ∃ hA : IsManifold IK ∞ (ActualNativeFixedLevel m c),
        letI := hA
        ∃ β : SymplecticForm K (ActualNativeFixedLevel m c),
          β.form=Form.pullback (E:=K) (s∘(Subtype.val : ActualNativeFixedLevel m c→X)) η ∧
          ∀ x : ActualNativeFixedLevel m c,Nonempty (ActualSeparatedIsotropyLinearization H K x) := by
  obtain ⟨hInv,A,hA,β,hβ,_,hChart⟩ := actual_literal_level_separated_isotropy_chart m c s η hL
  exact ⟨hInv,A,hA,β,hβ,hChart⟩

#print axioms raw_true_literal_level_stabilizer_chart_with_original_form
end Literal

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

theorem raw_true_original_regular_point_literal_level_linearization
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
            ∀ c : TD,ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualLiteralLevelSeparatedIsotropyChart (H:=ψ.stabilizer p)
                (K:=ActualStandardLevelCoordinates A.normal TD) (μ∘s) c s w.form :=
  exists_actual_original_regular_literal_level_isotropy_linearization (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_true_original_regular_point_literal_level_linearization
end Original
end CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization.Raw

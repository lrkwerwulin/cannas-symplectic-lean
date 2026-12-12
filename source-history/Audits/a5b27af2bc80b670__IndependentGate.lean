import CannasHarness.Chapter30ActualOriginalRegularWithinWindowChartOverlap

/-! Raw checks of the literal two restricted opens, actual related
representatives and inverse, the quotient anchor, and pointwise
two-vector evaluation of the original pullback compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4350000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap.Raw
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart

section Literal
variable {H E L Y : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_true_h_related_representatives_and_overlap_domains {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (h : H) (β : Form E L 2) (anchor : L→Y)
    (u : C₁.neighborhood.carrier) (v : C₂.neighborhood.carrier) (hRel : h•u.val=v.val)
    (hData : ActualSameWindowIsotropyTransition C₁ C₂ h β anchor) :
    ∃ Q : PartialDiffeomorph IE IE E E ∞,
      IsOpen Q.source ∧ IsOpen Q.target ∧
      (∀ z : E,z∈Q.source ↔ z∈C₁.chart.target ∧ h•C₁.chart.symm z∈C₂.neighborhood.carrier) ∧
      (∀ z : E,z∈Q.target ↔ z∈C₂.chart.target ∧ h⁻¹•C₂.chart.symm z∈C₁.neighborhood.carrier) ∧
      (∀ z : E,z∈Q.source → anchor (C₂.chart.symm (Q z))=anchor (C₁.chart.symm z)) ∧
      C₁.chart u.val∈Q.source ∧ C₂.chart v.val∈Q.target ∧
      Q (C₁.chart u.val)=C₂.chart v.val ∧ Q.symm (C₂.chart v.val)=C₁.chart u.val := by
  obtain ⟨Q,hS,hT,_,_,_,_,hA,hRep⟩ := hData
  refine ⟨Q,Q.open_source,Q.open_target,?_,?_,fun _ hz=>hA hz,hRep u v hRel⟩
  · intro z
    (rw [hS]; rfl)
  · intro z
    (rw [hT]; rfl)

#print axioms raw_true_h_related_representatives_and_overlap_domains

theorem raw_overlap_pullback_two_vector_eval_in_both_directions {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (h : H) (β : Form E L 2) (anchor : L→Y)
    (hData : ActualSameWindowIsotropyTransition C₁ C₂ h β anchor) :
    let β₁ : Form E E 2 := Form.pullback (E:=E) (C₁.chart.symm : E→L) β
    let β₂ : Form E E 2 := Form.pullback (E:=E) (C₂.chart.symm : E→L) β
    ∃ Q : PartialDiffeomorph IE IE E E ∞,
      (∀ p : E,p∈Q.source → ∀ u v : E,
        Form.eval₂ (Form.pullback (E:=E) (Q : E→E) β₂) p u v=Form.eval₂ β₁ p u v) ∧
      ∀ p : E,p∈Q.target → ∀ u v : E,
        Form.eval₂ (Form.pullback (E:=E) (Q.symm : E→E) β₁) p u v=Form.eval₂ β₂ p u v := by
  obtain ⟨Q,_,_,_,_,hF,hB,_,_⟩ := hData
  exact ⟨Q,fun p hp u v=>congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ=>A ![u,v]) (hF p hp),
    fun p hp u v=>congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ=>A ![u,v]) (hB p hp)⟩

#print axioms raw_overlap_pullback_two_vector_eval_in_both_directions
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

theorem raw_true_original_same_window_two_chart_overlap_and_signed_form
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
              ActualOriginalLiteralLevelOneChartLinearModel (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form ∧
              ActualOriginalLiteralLevelWithinWindowOverlap (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form :=
  exists_actual_original_regular_literal_level_within_window_overlap (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_true_original_same_window_two_chart_overlap_and_signed_form
end Original
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap.Raw

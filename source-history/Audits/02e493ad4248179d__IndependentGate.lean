import CannasHarness.Chapter30ActualOriginalRegularTripleOverlapCocycle

/-! Raw checks expose the exact actual product order, two triple
open domains, all three original representatives, and strict
pointwise signed-form evaluations under both maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle.Raw
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart Ch30ActualSameWindowIsotropyOverlap

section Literal
variable {H E L Y : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_exact_product_three_original_anchors_and_domains {x₁ x₂ x₃ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (C₃ : ActualSeparatedIsotropyLinearization H E x₃)
    (h k : H) (β : Form E L 2) (anchor : L→Y)
    (hData : ActualSameWindowIsotropyTripleCocycle C₁ C₂ C₃ h k β anchor) :
    ∃ T S : Diffeomorph IE IE L L ∞,
      let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
      let D := actualIsotropyChartOverlapLift C₁.chart C₃.chart (T.trans S)
      let Q := actualIsotropyTripleOverlapLift C₁.chart C₂.chart C₃.chart T S
      (∀ u : L,(T.trans S) u=(k*h)•u ∧ (T.trans S) u=k•(h•u)) ∧
      IsOpen Q.source ∧ IsOpen Q.target ∧
      (∀ z : E,z∈Q.source ↔
        (z∈C₁.chart.target ∧ h•C₁.chart.symm z∈C₂.neighborhood.carrier) ∧
          (k*h)•C₁.chart.symm z∈C₃.neighborhood.carrier) ∧
      (∀ z : E,z∈Q.target ↔
        (z∈C₃.chart.target ∧ k⁻¹•C₃.chart.symm z∈C₂.neighborhood.carrier) ∧
          (k*h)⁻¹•C₃.chart.symm z∈C₁.neighborhood.carrier) ∧
      (∀ z : E,z∈Q.source →
        Q z=D z ∧ anchor (C₂.chart.symm (F z))=anchor (C₁.chart.symm z) ∧
          anchor (C₃.chart.symm (Q z))=anchor (C₁.chart.symm z)) ∧
      ∀ z : E,z∈Q.target →
        Q.symm z=D.symm z ∧ anchor (C₁.chart.symm (Q.symm z))=anchor (C₃.chart.symm z) := by
  obtain ⟨T,S,_,_,hp,hOS,hOT,_,_,hF,hB,hMid,hEnd,hRev,_,_,_⟩ := hData
  let Q := actualIsotropyTripleOverlapLift C₁.chart C₂.chart C₃.chart T S
  refine ⟨T,S,fun u=>⟨congrFun hp u,(congrFun hp u).trans (mul_smul k h u)⟩,
    Q.open_source,Q.open_target,?_,?_,fun _ hz=>⟨hF hz,hMid hz,hEnd hz⟩,
    fun _ hz=>⟨hB hz,hRev hz⟩⟩
  · intro z
    (rw [hOS]; rfl)
  · intro z
    (rw [hOT]; rfl)

#print axioms raw_exact_product_three_original_anchors_and_domains

theorem raw_actual_three_representatives_and_signed_tensor_cocycle {x₁ x₂ x₃ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (C₃ : ActualSeparatedIsotropyLinearization H E x₃)
    (h k : H) (β : Form E L 2) (anchor : L→Y)
    (u : C₁.neighborhood.carrier) (v : C₂.neighborhood.carrier) (w : C₃.neighborhood.carrier)
    (huv : h•u.val=v.val) (hvw : k•v.val=w.val)
    (hData : ActualSameWindowIsotropyTripleCocycle C₁ C₂ C₃ h k β anchor) :
    ∃ T S : Diffeomorph IE IE L L ∞,
      let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
      let D := actualIsotropyChartOverlapLift C₁.chart C₃.chart (T.trans S)
      let Q := actualIsotropyTripleOverlapLift C₁.chart C₂.chart C₃.chart T S
      let β₁ : Form E E 2 := Form.pullback (E:=E) (C₁.chart.symm : E→L) β
      let β₃ : Form E E 2 := Form.pullback (E:=E) (C₃.chart.symm : E→L) β
      C₁.chart u.val∈Q.source ∧ C₃.chart w.val∈Q.target ∧
      F (C₁.chart u.val)=C₂.chart v.val ∧ Q (C₁.chart u.val)=C₃.chart w.val ∧
      D (C₁.chart u.val)=C₃.chart w.val ∧ Q.symm (C₃.chart w.val)=C₁.chart u.val ∧
      (∀ p : E,p∈Q.source → ∀ a b : E,
        Form.eval₂ (Form.pullback (E:=E) (Q : E→E) β₃) p a b=Form.eval₂ β₁ p a b) ∧
      ∀ p : E,p∈Q.target → ∀ a b : E,
        Form.eval₂ (Form.pullback (E:=E) (Q.symm : E→E) β₁) p a b=Form.eval₂ β₃ p a b := by
  obtain ⟨T,S,_,_,_,_,_,_,_,_,_,_,_,_,hβF,hβB,hRep⟩ := hData
  obtain ⟨h₁,h₃,hMid,hQ,hD,hInv⟩ := hRep u v w huv hvw
  exact ⟨T,S,h₁,h₃,hMid,hQ,hD,hInv,
    fun p hz a b=>congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ=>B ![a,b]) (hβF p hz),
    fun p hz a b=>congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ=>B ![a,b]) (hβB p hz)⟩

#print axioms raw_actual_three_representatives_and_signed_tensor_cocycle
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

theorem raw_original_regular_window_exact_triple_cocycle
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
                ψ μ O s (ψ.stabilizer p) Q c w.form ∧
              ActualOriginalLiteralLevelWithinWindowTripleOverlap (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form :=
  exists_actual_original_regular_literal_level_triple_overlap (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_regular_window_exact_triple_cocycle
end Original
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle.Raw

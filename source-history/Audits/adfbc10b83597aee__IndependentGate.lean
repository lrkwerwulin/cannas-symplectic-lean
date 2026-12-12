import CannasHarness.Chapter30ActualOriginalRegularOverlapLabelAmbiguity

/-! Literal label and group membership checks at actual representatives
and germ equality precisely for trivial native derivative discrepancy.
Faithfulness is a hypothesis of a separate implication only. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity.Raw
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralAmbientIsotropy Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization Ch30ActualSameWindowIsotropyOverlap Ch30ActualSameWindowIsotropyCocycle

section ActualLabel
variable {G L : Type*} [Group G]

theorem raw_exact_two_label_differences_and_actual_embedded_conjugacy
    (H : Subgroup G) [MulAction H L] (u v : L) (h : H) (hh : h•u=v) :
    (∀ k : H,k•u=v ↔ h⁻¹*k∈MulAction.stabilizer H u) ∧
    (∀ k : H,k•u=v ↔ k*h⁻¹∈MulAction.stabilizer H v) ∧
    (MulAction.stabilizer H v).map H.subtype=
      ((MulAction.stabilizer H u).map H.subtype).map (MulAut.conj (h:G)).toMonoidHom :=
  ⟨actual_overlap_label_source_difference_iff hh,actual_overlap_label_target_difference_iff hh,
    actual_overlap_embedded_point_stabilizer_conjugate H hh⟩

#print axioms raw_exact_two_label_differences_and_actual_embedded_conjugacy
end ActualLabel

section Germ
variable {H E L : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_exact_lift_modulo_true_target_isotropy_and_native_kernel {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂) (h k : H) (u v : L)
    (hData : ActualSameWindowLabelAmbiguityAt C₁ C₂ h k u v) :
    ∃ (T S : Diffeomorph IE IE L L ∞) (d : MulAction.stabilizer H x₂),
      let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
      let G := actualIsotropyChartOverlapLift C₁.chart C₂.chart S
      let J := actualStabilizerNativeJet (E:=E) x₂ d
      let z := C₁.chart u
      d.val=k*h⁻¹ ∧ d.val•v=v ∧ F.source=G.source ∧ z∈F.source ∧ J (C₂.chart v)=C₂.chart v ∧
      (G : E→E)=ᶠ[𝓝 z](fun p=>J (F p)) ∧
      (((F : E→E)=ᶠ[𝓝 z](G : E→E)) ↔ ∀ w : E,J w=w) ∧
      ((∀ a : MulAction.stabilizer H x₂,a.val∈MulAction.stabilizer H v →
          actualStabilizerNativeJet (E:=E) x₂ a=ContinuousLinearMap.id ℝ E → a=1) →
        (((F : E→E)=ᶠ[𝓝 z](G : E→E)) ↔ h=k)) := by
  obtain ⟨T,S,_,_,_,_,d,hM,hK,hF⟩ := hData
  obtain ⟨hd,hv,hS,hBase,hJ,_,hg⟩ := hM
  refine ⟨T,S,d,hd,MulAction.mem_stabilizer_iff.mp hv,hS,hBase,hJ,hg,?_,hF⟩
  refine hK.trans ⟨fun e w=>DFunLike.congr_fun e w,?_⟩
  intro he
  apply ContinuousLinearMap.ext
  intro w
  exact he w

#print axioms raw_exact_lift_modulo_true_target_isotropy_and_native_kernel
end Germ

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

theorem raw_original_regular_window_actual_label_isotropy_and_germ_kernel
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
            ∀ c : TD,ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelWithinWindowTripleOverlap (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c w.form ∧
              ActualOriginalLiteralLevelSameWindowLabelAmbiguity (K:=ActualStandardLevelCoordinates A.normal TD)
                ψ μ O s (ψ.stabilizer p) Q c :=
  exists_actual_original_regular_literal_level_overlap_label_ambiguity (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_regular_window_actual_label_isotropy_and_germ_kernel
end Original
end CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity.Raw

import CannasHarness.Chapter30ActualSmoothPhaseSliceSymplecticForm
import CannasHarness.Chapter30ActualSmoothPhaseLevelAtlasTangentComparison

/-! On the canonically constructed actual smooth fixed level, the
unit-section pullback itself is symplectic. Its value equals the
signed upstairs form on each representative of the true quotient,
under the equivalence identified by the actual projection jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3450000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualPhaseTangentReduction

variable {G D B K X E : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

def ActualNativePhaseSliceRepresentativeComparison
    [ChartedSpace E (G×X)] [IsManifold IE ∞ (G×X)]
    (Ψ : SmoothAction D G E (G×X)) (w : SymplecticForm E (G×X))
    (f : G×X→TD) (hHam : IsMomentMap Ψ w f) (m : X→TD) (c : TD)
    [ChartedSpace K (ActualNativeFixedLevel m c)] (β : Form K (ActualNativeFixedLevel m c) 2) : Prop :=
  ∀ x : ActualNativeFixedLevel m c,
    let p := actualFixedLevelUnit (G:=G) m c x
    ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K,
      (∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
        (mfderiv 𝓘(ℝ,K) IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
            (e (Submodule.Quotient.mk u)) =
          (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u.val) ∧
      ∀ u v : actualNativePhaseLevelJetModule (E:=E) f p,
        Form.eval₂ β x (e (Submodule.Quotient.mk u)) (e (Submodule.Quotient.mk v)) =
          Form.eval₂ w.form p u.val v.val

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IKS" => 𝓘(ℝ,KS)

theorem actual_canonical_phase_slice_reduced_form
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (c : TD)
    (hm : ContMDiff IB Iμ ∞ m) (hFact : f=m∘(Prod.snd : G×X→X))
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB Iμ m x.val : B→L[ℝ]TD))
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let hDim := actual_native_fixed_level_standard_finrank m c hRank
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    letI : IsManifold IKS ∞ (ActualNativeFixedLevel m c) :=
      actual_native_fixed_level_isManifold m hm c hRank hDim
    ∀ hHam : IsMomentMap Ψ w f,
      ∃ β : SymplecticForm KS (ActualNativeFixedLevel m c),
        β.form=Form.pullback (E:=KS) (actualFixedLevelUnit (G:=G) m c) w.form ∧
          ActualNativePhaseSliceRepresentativeComparison (B:=B) Ψ w f hHam m c β.form := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let hDim := actual_native_fixed_level_standard_finrank m c hRank
  letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
  letI : IsManifold IKS ∞ (ActualNativeFixedLevel m c) :=
    actual_native_fixed_level_isManifold m hm c hRank hDim
  let a := actualFixedLevelUnit (G:=G) m c
  change ∀ hHam : IsMomentMap Ψ w f,
      ∃ β : SymplecticForm KS (ActualNativeFixedLevel m c),
        β.form=Form.pullback (E:=KS) a w.form ∧
          ActualNativePhaseSliceRepresentativeComparison (B:=B) Ψ w f hHam m c β.form
  intro hHam
  have hT := (actual_adapted_phase_level_tangent_comparison hmul q hq f m hm hFact c hRank w).2.2 hHam
  have hi := actual_native_fixed_level_inclusion_smooth m hm c hRank hDim
  have hI (x : ActualNativeFixedLevel m c) :
      Injective (mfderiv IKS IB (Subtype.val : ActualNativeFixedLevel m c→X) x : KS→L[ℝ]B) :=
    (actual_native_fixed_level_inclusion_jet_range m hm c hRank hDim x).1
  let β : SymplecticForm KS (ActualNativeFixedLevel m c) :=
    ⟨Form.pullback (E:=KS) a w.form,
      actual_fixed_level_unit_pullback_symplectic hmul q hq f m c hm hFact hRank hi hI w hHam hT⟩
  refine ⟨β,rfl,fun x=>?_⟩
  obtain ⟨e,he⟩ := hT x
  refine ⟨e,he,fun u v=>?_⟩
  have hEq := actual_fixed_level_unit_pullback_quotient_agrees hmul q hq f m c hFact hi x w hHam e (hI x) he
  exact (hEq (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)).trans
    (actual_native_phase_reduced_tangent_form_on_representatives Ψ w f hHam (a x) u v)

#print axioms ActualNativePhaseSliceRepresentativeComparison
#print axioms actual_canonical_phase_slice_reduced_form
end CannasHarness.Smooth.Ch30ActualSliceReducedForm

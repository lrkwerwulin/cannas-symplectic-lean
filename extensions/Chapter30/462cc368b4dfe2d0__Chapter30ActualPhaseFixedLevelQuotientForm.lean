import CannasHarness.Chapter30ActualPhaseFixedLevelUnitJet
import CannasHarness.Chapter30ActualNativePhaseReducedTangentForm
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian

/-! Evaluate the actual unit-section pullback against the frozen
actual tangent quotient form. Lifting by the two genuine derivatives
gives the same quotient class, not just another isomorphic space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualPhaseTangentReduction Ch30FiniteCoverVolume

variable {G D B K X E N : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_fixed_level_unit_pullback_quotient_agrees
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (c : TD)
    (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (x : ActualNativeFixedLevel m c)
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let p := actualFixedLevelUnit (G:=G) m c x
    let J : K→L[ℝ]B := mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x
    let Q : E→L[ℝ]B := mfderiv IE IB (Prod.snd : G×X→X) p
    ∀ (hHam : IsMomentMap Ψ w f)
      (e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K),
      Injective J →
      (∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
        J (e (Submodule.Quotient.mk u))=Q u.val) →
      ∀ u v : ActualNativePhaseReducedTangent Ψ w f hHam p,
        Form.eval₂ (Form.pullback (E:=K) (actualFixedLevelUnit (G:=G) m c) w.form) x (e u) (e v) =
          actualNativePhaseReducedTangentForm Ψ w f hHam p u v := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let a := actualFixedLevelUnit (G:=G) m c
  let p := a x
  let J : K→L[ℝ]B := mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x
  let Q : E→L[ℝ]B := mfderiv IE IB (Prod.snd : G×X→X) p
  let L : K→L[ℝ]E := mfderiv IK IE a x
  change ∀ (hHam : IsMomentMap Ψ w f)
      (e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K),
      Injective J →
      (∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
        J (e (Submodule.Quotient.mk u))=Q u.val) →
      ∀ u v : ActualNativePhaseReducedTangent Ψ w f hHam p,
        Form.eval₂ (Form.pullback (E:=K) a w.form) x (e u) (e v) =
          actualNativePhaseReducedTangentForm Ψ w f hHam p u v
  intro hHam e hInj hProj u v
  have hJet := actual_fixed_level_unit_jet_comp q hq f m c hFact hi hHam.smooth x
  let U := actualNativePhaseLevelJetModule (E:=E) f p
  let r (b : K) : U := ⟨L b,DFunLike.congr_fun hJet.1 b⟩
  have hr (b : K) : e (Submodule.Quotient.mk (r b))=b :=
    hInj ((hProj (r b)).trans (DFunLike.congr_fun hJet.2 b))
  have hc (z : ActualNativePhaseReducedTangent Ψ w f hHam p) :
      Submodule.Quotient.mk (r (e z))=z := e.injective (hr (e z))
  have hv := actual_native_phase_reduced_tangent_form_on_representatives Ψ w f hHam p
    (r (e u)) (r (e v))
  rw [hc u,hc v] at hv
  exact (actual_cover_native_form_pullback_eval₂ a w.form x (e u) (e v)).trans hv.symm

#print axioms actual_fixed_level_unit_pullback_quotient_agrees
end CannasHarness.Smooth.Ch30ActualSliceReducedForm

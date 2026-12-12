import CannasHarness.Chapter30ActualPhaseFixedLevelQuotientForm

/-! The actual unit-section pullback is smooth and closed by native
pullback calculus, and nondegenerate from the already proved
pointwise quotient and actual tangent comparison. Its value on
each literal jet representative is also the original signed value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3450000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualPhaseTangentReduction Ch27NativePullback

variable {G D B K X E N : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_fixed_level_unit_pullback_symplectic
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (c : TD)
    (hm : ContMDiff IB Iμ ∞ m) (hFact : f=m∘(Prod.snd : G×X→X))
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB Iμ m x.val : B→L[ℝ]TD))
    [ChartedSpace K (ActualNativeFixedLevel m c)] [IsManifold IK ∞ (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (hInj : ∀ x : ActualNativeFixedLevel m c,
      Injective (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B))
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    ∀ hHam : IsMomentMap Ψ w f,
      (∀ x : ActualNativeFixedLevel m c,
        let p := actualFixedLevelUnit (G:=G) m c x
        ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K,
          ∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
            (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
                (e (Submodule.Quotient.mk u)) =
              (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u.val) →
      (Form.pullback (E:=K) (actualFixedLevelUnit (G:=G) m c) w.form).IsSymplectic := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let a := actualFixedLevelUnit (G:=G) m c
  have ha := actual_fixed_level_unit_smooth m c hi q hq
  change ∀ hHam : IsMomentMap Ψ w f,
      (∀ x : ActualNativeFixedLevel m c,
        let p := a x
        ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K,
          ∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
            (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
                (e (Submodule.Quotient.mk u)) =
              (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u.val) →
      (Form.pullback (E:=K) a w.form).IsSymplectic
  intro hHam hComp
  refine ⟨native_pullback_smooth a ha w.form w.isSymplectic.1,
    native_pullback_closed a ha w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
  intro x u hu
  let p := a x
  obtain ⟨e,he⟩ := hComp x
  have hEq := actual_fixed_level_unit_pullback_quotient_agrees hmul q hq f m c hFact hi x w hHam e
    (hInj x) he
  have hR : Surjective (actualNativePhaseMomentJet (E:=E) f p) :=
    actual_adapted_phase_moment_rank_from_slice q hq f m hm hFact p (hRank x)
  have hz : e.symm u=0 := by
    apply actual_native_phase_reduced_tangent_form_nondegenerate Ψ w f hHam p hR
    intro v
    have h := hEq (e.symm u) v
    rw [e.apply_symm_apply] at h
    exact h.symm.trans (hu (e v))
  exact e.symm.injective (hz.trans (map_zero e.symm).symm)

#print axioms actual_fixed_level_unit_pullback_symplectic
end CannasHarness.Smooth.Ch30ActualSliceReducedForm

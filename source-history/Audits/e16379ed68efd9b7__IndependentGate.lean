import CannasHarness.Chapter30ActualOriginalPhaseSliceSymplecticForm

/-! Check the derivative of the actual old orbit-quotient section,
and expand the final original symplectic slice result without
supplying a reduced form, a tangent quotient comparison, or a
smooth structure on the slice level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3350000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm.Raw
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualPhaseTangentReduction Ch30FiniteCoverVolume

section Unit
variable {G D B K X E N Y : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) IB
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)

theorem raw_true_unit_level_section_jet
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→Y) (m : X→Y) (c : Y)
    (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K {x : X // m x=c}]
    (hi : ContMDiff IK IB ∞ (Subtype.val : {x : X // m x=c}→X))
    (hf : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq; ContMDiff IE IY ∞ f)
    (x : {x : X // m x=c}) (v : K) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    let a : {y : X // m y=c}→G×X := Subtype.val∘actualPhaseSliceLevelSection f m hFact c
    let p := a x
    let u := (mfderiv IK IE a x : K→L[ℝ]E) v
    ContMDiff IK IE ∞ a ∧
    (mfderiv IE IY f p : E→L[ℝ]Y) u=0 ∧
    (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u =
      (mfderiv IK IB (Subtype.val : {y : X // m y=c}→X) x : K→L[ℝ]B) v := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  have h := actual_fixed_level_unit_jet_comp q hq f m c hFact hi hf x
  exact ⟨actual_fixed_level_unit_smooth m c hi q hq,DFunLike.congr_fun h.1 v,DFunLike.congr_fun h.2 v⟩

#print axioms raw_true_unit_level_section_jet
end Unit

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IKS" => 𝓘(ℝ,KS)

theorem raw_original_phase_slice_actual_form_and_signed_representatives
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) (c : TD) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    let f := μ∘(Subtype.val : O→M)∘q
    let m := μ∘s
    ∃ (hHam : IsMomentMap Ψ wUp f) (A : ChartedSpace KS {x : X // m x=c}),
      letI := A
      ∃ hA : IsManifold IKS ∞ {x : X // m x=c},
        letI := hA
        ∃ β : Form KS {x : X // m x=c} 2,
          β.IsSmooth ∧ β.IsClosed ∧ β.IsNondegenerate ∧
          β=Form.pullback (E:=KS) (s∘(Subtype.val : {x : X // m x=c}→X)) w.form ∧
          ∀ x : {x : X // m x=c},
            let p : G×X := ((1:G),x.val)
            ∃ e : ActualNativePhaseReducedTangent Ψ wUp f hHam p ≃ₗ[ℝ] KS,
              (∀ u : actualNativePhaseLevelJetModule (E:=ES) f p,
                (mfderiv IKS IB (Subtype.val : {x : X // m x=c}→X) x : KS→L[ℝ]B)
                    (e (Submodule.Quotient.mk u)) =
                  (mfderiv IS IB (Prod.snd : G×X→X) p : ES→L[ℝ]B) u.val) ∧
              ∀ u v : actualNativePhaseLevelJetModule (E:=ES) f p,
                Form.eval₂ β x (e (Submodule.Quotient.mk u)) (e (Submodule.Quotient.mk v)) =
                  Form.eval₂ wUp.form p u.val v.val := by
  obtain ⟨hHam,A,hA,β,hβ,hQ⟩ :=
    actual_original_signed_phase_slice_symplectic_form (n:=n) ψ w hω μ hμ hmul O s q hq hPhase c
  exact ⟨hHam,A,hA,β.form,β.isSymplectic.1,β.isSymplectic.2.1,β.isSymplectic.2.2,hβ,hQ⟩

#print axioms raw_original_phase_slice_actual_form_and_signed_representatives
end Original
end CannasHarness.Smooth.Ch30ActualSliceReducedForm.Raw

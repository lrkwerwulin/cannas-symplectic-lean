import CannasHarness.Chapter11ViterboActualOriginalStandardR2n
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
open CannasHarness.Smooth Ch11ViterboActualOriginalStandardR2n
open Ch11ViterboActualStandardEvenPhaseSpace Ch11ViterboActualInducedLiouvilleExterior
open Ch11ActualReebCurveNormalization Ch10GrayNativeContactCoordinates
variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "E[" n "]" => ActualViterboStandardPhase n

theorem auditOriginalStandardR2nCompactContactTypeHasTrueNonconstantReeb
    (n : ℕ) [NeZero n]
    (i : M→E[n]) (hi : ContMDiff IM 𝓘(ℝ,E[n]) ∞ i) (hEmb : Injective i)
    (hImm : ∀p,Injective (mfderiv IM 𝓘(ℝ,E[n]) i p))
    (hd : 2*n=1+Module.finrank ℝ F)
    (V : E[n]→E[n]) {W : Set E[n]} (hW : IsOpen W) (hV : ContDiffOn ℝ ∞ V W)
    (hIn : ∀p,i p∈W) (hTr : ∀p,V (i p)∉range (mfderiv IM 𝓘(ℝ,E[n]) i p))
    (hConf : ∀ x∈W,∀u v,inner ℝ (actualViterboStandardPhaseJ n (fderiv ℝ V x u)) v+
      inner ℝ (actualViterboStandardPhaseJ n u) (fderiv ℝ V x v)=inner ℝ (actualViterboStandardPhaseJ n u) v) :
    let α : Form F M 1 := Form.pullback i (actualViterboNativeLiouvillePotential (actualViterboStandardPhaseJ n) V)
    α.IsContactForm ∧
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IM ∞ η ∧ Periodic η P ∧ (∃t,η t≠η 0) ∧
      ∀t,Form.eval₁ α (η t) (actualReebCharacteristicVelocity (E:=F) η t)=1 ∧
        ∀v : F,Form.eval₂ (Form.exteriorDerivative α) (η t)
          (actualReebCharacteristicVelocity (E:=F) η t) v=0 :=
  actual_viterbo_original_compact_standard_R2n_contact_type_has_nonconstant_closed_reeb n i hi hEmb hImm hd V hW hV hIn hTr hConf

#print axioms auditOriginalStandardR2nCompactContactTypeHasTrueNonconstantReeb
#print axioms Ch11ViterboActualLiouvilleFlowCollar.actual_viterbo_given_local_liouville_field_builds_native_contact_collar
#print axioms Ch11ViterboActualOriginalEuclideanContactType.actual_viterbo_original_compact_euclidean_contact_type_has_closed_reeb
#print axioms actual_viterbo_standard_phase_J_standard_pairing

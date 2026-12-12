import CannasHarness.Chapter11ViterboActualOriginalEuclideanContactType
import CannasHarness.Chapter11ViterboActualStandardEvenPhaseSpace

/-! The literal standard ℝ^(2n) instance of the compact connected
Euclidean contact-type branch. The two coordinate blocks have
the actual canonical symplectic form; no free complex structure
parameter remains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualOriginalStandardR2n
open Ch11ViterboActualOriginalEuclideanContactType Ch11ViterboActualStandardEvenPhaseSpace
open Ch11ViterboActualInducedLiouvilleExterior Ch11ActualReebCurveNormalization
open Ch10GrayNativeContactCoordinates
variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "E[" n "]" => ActualViterboStandardPhase n

theorem actual_viterbo_original_compact_standard_R2n_contact_type_has_nonconstant_closed_reeb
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
          (actualReebCharacteristicVelocity (E:=F) η t) v=0 := by
  have hd' : Module.finrank ℝ E[n]=1+Module.finrank ℝ F := by
    rw [finrank_euclideanSpace,Fintype.card_sum,Fintype.card_fin]
    omega
  exact actual_viterbo_original_compact_euclidean_contact_type_has_closed_reeb
    (actualViterboStandardPhaseJ n) (actual_viterbo_standard_phase_J_square n)
    (actual_viterbo_standard_phase_J_orthogonal n) i hi hEmb hImm hd' V hW hV hIn hTr hConf

#print axioms actual_viterbo_original_compact_standard_R2n_contact_type_has_nonconstant_closed_reeb
end CannasHarness.Smooth.Ch11ViterboActualOriginalStandardR2n

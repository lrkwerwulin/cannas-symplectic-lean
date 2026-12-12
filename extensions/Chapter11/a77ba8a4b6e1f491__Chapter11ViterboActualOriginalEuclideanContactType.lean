import CannasHarness.Chapter11ViterboActualLiouvilleFlowCollar
import CannasHarness.Chapter11ViterboActualTransverseContactKernel
import CannasHarness.Chapter11ViterboActualIntrinsicSignedReeb
import CannasHarness.Chapter11ViterboActualReebFromProductCollar

/-! The explicit Euclidean contact-type branch: for the original
compact connected embedded hypersurface and genuine local
transverse Liouville field, use the literal induced form and
construct an actual nonconstant normalized positive-period Reeb
curve. The result does not assume a Reeb field, collar, defining
function, or critical orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualOriginalEuclideanContactType
open Ch11ViterboActualLiouvilleFlowCollar Ch11ViterboActualInducedLiouvilleExterior
open Ch11ViterboActualTransverseContactKernel Ch11ViterboActualReebFromProductCollar
open Ch11ViterboActualIntrinsicSignedReeb Ch11ActualReebCurveNormalization
open Ch10GrayNativeContactCoordinates
variable {E F M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_viterbo_original_compact_euclidean_contact_type_has_closed_reeb
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (i : M→E) (hi : ContMDiff IM IE ∞ i) (hEmb : Injective i)
    (hImm : ∀p,Injective (mfderiv IM IE i p))
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F)
    (V : E→E) {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ ∞ V W)
    (hIn : ∀p,i p∈W) (hTr : ∀p,V (i p)∉range (mfderiv IM IE i p))
    (hConf : ∀ x∈W,∀u v,inner ℝ (J (fderiv ℝ V x u)) v+
      inner ℝ (J u) (fderiv ℝ V x v)=inner ℝ (J u) v) :
    let α : Form F M 1 := Form.pullback i (actualViterboNativeLiouvillePotential J V)
    α.IsContactForm ∧
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IM ∞ η ∧ Periodic η P ∧ (∃t,η t≠η 0) ∧
      ∀t,Form.eval₁ α (η t) (actualReebCharacteristicVelocity (E:=F) η t)=1 ∧
        ∀v : F,Form.eval₂ (Form.exteriorDerivative α) (η t)
          (actualReebCharacteristicVelocity (E:=F) η t) v=0 := by
  let α : Form F M 1 := Form.pullback i (actualViterboNativeLiouvillePotential J V)
  obtain ⟨hs,r,e,hr,he,_,he₀,hLeaf⟩ :=
    actual_viterbo_given_local_liouville_field_builds_native_contact_collar J hJ hJi i hi hEmb
      hImm hd V hW hV hIn hTr hConf
  have hBase (p : M) (u v : F) : Form.eval₂ (Form.exteriorDerivative α) p u v=
      inner ℝ (J (mfderiv IM IE i p u)) (mfderiv IM IE i p v) := by
    have h := hLeaf 0 (show (0:ℝ)∈Ioo (-(3*r)) (3*r) from ⟨by linarith,by linarith⟩) p u v
    dsimp only at h
    rw [show (fun q : M=>e (0,q))=i from funext he₀,Real.exp_zero,one_mul] at h
    exact h.symm
  have hα : α.IsContactForm := actual_viterbo_transverse_original_induced_oneform_is_contact
    J hJ hJi i V hImm hTr hd hs hBase
  have hRank : 1<Module.rank ℝ E := by
    have hFpos : 0<Module.finrank ℝ F := Module.finrank_pos_iff.mpr inferInstance
    rw [←Module.finrank_eq_rank]
    exact_mod_cast (show 1<Module.finrank ℝ E by omega)
  have hh (s : ℝ) (hx : s∈Ioo (-r) r) : s∈Ioo (-(3*r)) (3*r) :=
    ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  obtain ⟨T,γ,hT,hγ,hγP,hReg,hChar⟩ :=
    actual_viterbo_regular_closed_characteristic_from_actual_euclidean_contact_collar J hJ hJi hRank
      α e hr he (fun s hs=>hLeaf s (hh s hs))
  obtain ⟨P,η,hP,hη,hηP,_,hN⟩ :=
    actual_viterbo_intrinsic_closed_reeb_from_regular_characteristic α hα γ hγ hT hγP hReg hChar
  refine ⟨hα,P,η,hP,hη,hηP,?_,hN⟩
  by_contra! hC
  have heq : η=(fun _ : ℝ=>η 0) := funext hC
  have hVel : actualReebCharacteristicVelocity (E:=F) η (0:ℝ)=0 := by
    rw [actualReebCharacteristicVelocity,heq,mfderiv_const,zero_apply]
  have h := (hN 0).1
  rw [hVel] at h
  change α (η 0) (![0] : Fin 1→F)=1 at h
  rw [(α (η 0)).map_coord_zero 0 (by rfl)] at h
  exact zero_ne_one h

#print axioms actual_viterbo_original_compact_euclidean_contact_type_has_closed_reeb
end CannasHarness.Smooth.Ch11ViterboActualOriginalEuclideanContactType

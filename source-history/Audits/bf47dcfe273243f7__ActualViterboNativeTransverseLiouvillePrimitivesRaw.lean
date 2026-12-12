import CannasHarness.Chapter11ViterboActualLocalLiouvilleCompleteFlow
import CannasHarness.Chapter11ViterboActualLiouvilleFlowVariation
import CannasHarness.Chapter11ViterboActualTransverseContactKernel
import CannasHarness.Chapter11ViterboActualIntrinsicSignedReeb
import CannasHarness.Chapter11ViterboActualStandardEvenPhaseSpace

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
open CannasHarness.Smooth
open Ch11ViterboActualLiouvilleFlowVariation Ch11ViterboActualLocalLiouvilleCompleteFlow
open Ch11ViterboActualTransverseCollarJet Ch11ViterboActualInducedLiouvilleExterior
open Ch11ViterboActualTransverseContactKernel Ch11ViterboActualIntrinsicSignedReeb

theorem auditActualVariationalLiouvilleFullSignedScaling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E→L[ℝ]E) (P : ℝ×E→E) (hP : ContDiff ℝ ∞ P) (V : E→E) (hV : ContDiff ℝ ∞ V)
    (h0 : ∀x,P (0,x)=x)
    (hODE : ∀ t x,HasDerivAt (fun s : ℝ=>P (s,x)) (V (P (t,x))) t)
    {W : Set E}
    (hConf : ∀ y∈W,∀u v,inner ℝ (J (fderiv ℝ V y u)) v+
      inner ℝ (J u) (fderiv ℝ V y v)=inner ℝ (J u) v)
    {l h : ℝ} (hL : l<0) (hH : 0<h) (x u v : E)
    (hStay : ∀t∈Ioo l h,P (t,x)∈W) :
    ∀t∈Ioo l h,
      let A := fderiv ℝ (fun y=>P (t,y)) x
      inner ℝ (J (A u)) (A v)=Real.exp t*inner ℝ (J u) v :=
  actual_viterbo_original_local_liouville_flow_scales_form J P hP V hV h0 hODE hConf hL hH x u v hStay

#print axioms auditActualVariationalLiouvilleFullSignedScaling
#print axioms actual_viterbo_local_transverse_flow_chart_at_zero
#print axioms actual_viterbo_local_smooth_field_has_compact_complete_extension
#print axioms actual_viterbo_induced_contact_exterior_native_pullback
#print axioms actual_viterbo_transverse_original_induced_oneform_is_contact
#print axioms actual_viterbo_intrinsic_closed_reeb_from_regular_characteristic
#print axioms Ch11ViterboActualStandardEvenPhaseSpace.actual_viterbo_standard_phase_J_standard_pairing

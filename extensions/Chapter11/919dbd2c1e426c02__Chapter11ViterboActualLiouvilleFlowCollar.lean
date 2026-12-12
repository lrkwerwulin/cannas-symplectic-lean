import CannasHarness.Chapter11ViterboActualLocalLiouvilleCompleteFlow
import CannasHarness.Chapter11ViterboActualUniformTransverseProduct
import CannasHarness.Chapter11ViterboActualLiouvilleFlowVariation
import CannasHarness.Chapter11ViterboActualInducedLiouvilleExterior

/-! The actual compact connected Euclidean contact-type
hypersurface has one uniform C∞ Liouville-flow collar around its
literal embedding. Its level slices have the exact exponential
scaling of the original induced contact exterior derivative.
There is no supplied collar, flow, or leaf form identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowCollar
open Ch11ViterboActualLocalLiouvilleCompleteFlow Ch11ViterboActualUniformTransverseProduct
open Ch11ViterboActualLiouvilleFlowVariation Ch11ViterboActualInducedLiouvilleExterior
open Ch10GrayNativeContactCoordinates Ch27NativePullback
variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace M] [Nonempty M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

theorem actual_viterbo_given_local_liouville_field_builds_native_contact_collar
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (i : M→E) (hi : ContMDiff IM IE ∞ i) (hEmb : Injective i)
    (hImm : ∀p,Injective (mfderiv IM IE i p))
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F)
    (V : E→E) {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ ∞ V W)
    (hIn : ∀p,i p∈W)
    (hTr : ∀p,V (i p)∉range (mfderiv IM IE i p))
    (hConf : ∀ x∈W,∀u v,inner ℝ (J (fderiv ℝ V x u)) v+
      inner ℝ (J u) (fderiv ℝ V x v)=inner ℝ (J u) v) :
    let α : Form F M 1 := Form.pullback i (actualViterboNativeLiouvillePotential J V)
    α.IsSmooth ∧
    ∃ (r : ℝ) (e : PartialDiffeomorph IP IE (ℝ×M) E ∞),0<r ∧
      e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M) ∧ e.target⊆W ∧
      (∀p,e (0,p)=i p) ∧
      ∀s∈Ioo (-(3*r)) (3*r),∀ (p : M) (u v : F),
        let D : F→L[ℝ]E := mfderiv IM IE (fun q : M=>e (s,q)) p
        inner ℝ (J (D u)) (D v)=Real.exp s*Form.eval₂ (Form.exteriorDerivative α) p u v := by
  let α : Form F M 1 := Form.pullback i (actualViterboNativeLiouvillePotential J V)
  obtain ⟨U,Y,P,hU,hIU,hUW,hY,_,hEq,hD,hP,hP0,hODE⟩ :=
    actual_viterbo_local_smooth_field_has_compact_complete_extension V hW hV
      (isCompact_range hi.continuous) (by rintro _ ⟨p,rfl⟩; exact hIn p)
  have hI (p : M) : i p∈U := hIU (mem_range_self p)
  have hCY (x : E) (hx : x∈U) (u v : E) :
      inner ℝ (J (fderiv ℝ Y x u)) v+inner ℝ (J u) (fderiv ℝ Y x v)=inner ℝ (J u) v := by
    rw [hD hx]
    exact hConf x (hUW hx) u v
  let Φ : ℝ×M→E := fun z=>P (z.1,i z.2)
  have hPS : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ P :=
    (actual_viterbo_euclidean_product_manifold_smooth_iff P).mpr hP
  have hΦ : ContMDiff IP IE ∞ Φ := hPS.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
  have hΦ0 (p : M) : Φ (0,p)=i p := hP0 (i p)
  have hΦT (p : M) : HasDerivAt (fun s : ℝ=>Φ (s,p)) (V (i p)) 0 := by
    have h := hODE 0 (i p)
    rw [hP0,hEq (hI p)] at h
    exact h
  obtain ⟨r,e,hr,he,hEU,hEΦ⟩ := actual_viterbo_compact_transverse_flow_out_has_uniform_product_collar
    Φ hΦ i hEmb hΦ0 (V∘i) hΦT hImm hTr hd hU hI
  have hα : Form.pullback i (actualViterboNativeLiouvillePotential J Y)=α := by
    funext p
    change (actualViterboNativeLiouvillePotential J Y (i p)).compContinuousLinearMap
      (mfderiv IM IE i p)=(actualViterboNativeLiouvillePotential J V (i p)).compContinuousLinearMap
      (mfderiv IM IE i p)
    simp only [actualViterboNativeLiouvillePotential,hEq (hI p)]
  have hαSm := native_pullback_smooth i hi (actualViterboNativeLiouvillePotential J Y)
    (actual_viterbo_native_liouville_potential_smooth J Y hY)
  rw [hα] at hαSm
  refine ⟨hαSm,r,e,hr,he,hEU.trans hUW,?_,?_⟩
  · intro p
    have hp : (0,p)∈e.source := by
      rw [he]
      exact ⟨⟨by linarith,by linarith⟩,trivial⟩
    exact (hEΦ hp).trans (hΦ0 p)
  · intro s hs p u v
    have hSrc (t : ℝ) (ht : t∈Ioo (-(3*r)) (3*r)) (q : M) : (t,q)∈e.source := by
      rw [he]
      exact ⟨ht,trivial⟩
    have hStay (t : ℝ) (ht : t∈Ioo (-(3*r)) (3*r)) : P (t,i p)∈U := by
      have hh := hEU (e.toPartialEquiv.map_source (hSrc t ht p))
      rwa [hEΦ (hSrc t ht p)] at hh
    let D : F→L[ℝ]E := mfderiv IM IE i p
    let A : E→L[ℝ]E := fderiv ℝ (fun y=>P (s,y)) (i p)
    have hLeaf : (fun q : M=>e (s,q))=(fun y : E=>P (s,y))∘i := funext (fun q=>hEΦ (hSrc s hs q))
    have hSm : ContDiff ℝ ∞ (fun y : E=>P (s,y)) := hP.comp (contDiff_const.prodMk contDiff_id)
    have hLeafD : (mfderiv IM IE (fun q : M=>e (s,q)) p : F→L[ℝ]E)=A.comp D := by
      rw [hLeaf,mfderiv_comp p (hSm.contMDiff.mdifferentiableAt (by simp))
        (hi.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    have hBase := actual_viterbo_induced_contact_exterior_native_pullback J hJ hJi Y hY i hi p
      (hCY (i p) (hI p)) u v
    rw [hα] at hBase
    change inner ℝ (J ((mfderiv IM IE (fun q : M=>e (s,q)) p) u))
      ((mfderiv IM IE (fun q : M=>e (s,q)) p) v)=_
    rw [hLeafD,hBase]
    exact actual_viterbo_original_local_liouville_flow_scales_form J P hP Y hY hP0 hODE hCY
      (by linarith only [hr]) (by linarith only [hr]) (i p) (D u) (D v) hStay s hs

#print axioms actual_viterbo_given_local_liouville_field_builds_native_contact_collar
end CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowCollar

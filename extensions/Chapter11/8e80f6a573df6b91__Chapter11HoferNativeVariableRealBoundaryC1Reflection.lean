import CannasHarness.Chapter11HoferNativeVariableReflectionJump

/-! Variable-coefficient real boundary reflection under genuine
edge alignment. The field is indexed by the actual source point;
the extension gains no higher regularity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

/-- A local continuous extension of equality from the open left
piece to the closed left piece. -/
theorem native_hofer_eqOn_closed_left_of_eqOn_open_left {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : P→Y} {U : Set P} (hU : IsOpen U)
    (hf : ContinuousOn f (U∩nativeHoferCRClosedLeft)) (hg : ContinuousOn g (U∩nativeHoferCRClosedLeft))
    (h : EqOn f g (U∩nativeHoferCROpenLeft)) :
    EqOn f g (U∩nativeHoferCRClosedLeft) := by
  intro z hz
  rcases lt_or_eq_of_le (show z.1≤0 from hz.2) with hn|he
  · exact h ⟨hz.1,hn⟩
  · letI : (𝓝[U∩nativeHoferCROpenLeft] z).NeBot :=
      (native_hofer_CR_edge_nontrivial_one_sided_filters hU hz.1 he).1
    have hs : U∩nativeHoferCROpenLeft⊆U∩nativeHoferCRClosedLeft :=
      fun w hw=>⟨hw.1,show w.1≤0 from (show w.1<0 from hw.2).le⟩
    have hEq : f=ᶠ[𝓝[U∩nativeHoferCROpenLeft] z] g := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact h hw
    exact tendsto_nhds_unique (((hf z hz).mono hs).congr' hEq) ((hg z hz).mono hs)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => V×V

theorem actual_native_hofer_variable_CR_on_closed_left (B : P→(W→L[ℝ]W)) (D : P→(P→L[ℝ]W))
    {U : Set P} (hU : IsOpen U) (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft))
    (hDc : ContinuousOn D (U∩nativeHoferCRClosedLeft))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,D z domainT=B z (D z domainS)) :
    ∀ z∈U∩nativeHoferCRClosedLeft,D z domainT=B z (D z domainS) :=
  fun _ hz=>native_hofer_eqOn_closed_left_of_eqOn_open_left hU
    (hDc.clm_apply continuousOn_const) (hB.clm_apply (hDc.clm_apply continuousOn_const))
    (fun z h=>hCR z h) hz

/-- Analytic pasting of literal first derivatives with the exact
edge jet condition; no standard constant-coefficient equation
occurs in this general pasting lemma. -/
theorem actual_native_hofer_even_odd_C1_of_edge_jet_match
    (v : P→W) (D : P→(P→L[ℝ]W)) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U) (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hD : ∀ z∈U∩nativeHoferCRClosedLeft,HasFDerivWithinAt v (D z) (U∩nativeHoferCRClosedLeft) z)
    (hDc : ContinuousOn D (U∩nativeHoferCRClosedLeft))
    (hComp : ∀ z∈U,z.1=0→nativeHoferMirroredDerivative (D z)=D z) :
    let f := nativeHoferEvenOddExtension v
    ContDiffOn ℝ 1 f U ∧
      EqOn (fderiv ℝ f) D (U∩nativeHoferCRClosedLeft) ∧
      EqOn (fderiv ℝ f) (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z)))
        (U∩nativeHoferCRClosedRight) := by
  let f := nativeHoferEvenOddExtension v
  let L := U∩nativeHoferCRClosedLeft
  let Q := U∩nativeHoferCRClosedRight
  have hm := native_hofer_source_mirror_maps_closed_pieces hMirror
  have hLat (z : P) (hz : z∈L) : HasFDerivAt f (D z) z := by
    rcases lt_or_eq_of_le (show z.1≤0 from hz.2) with hn|he
    · have hN : L∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
        (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hn)
          (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
      exact (actual_native_hofer_reflection_hasFDerivWithinAt_left v D hD hz).hasFDerivAt hN
    · exact (actual_native_hofer_reflection_boundary_hasFDerivAt_iff v D hU hMirror hTrace hD hz.1 he).mpr
        ((native_hofer_mirrored_derivative_eq_iff (D z)).mp (hComp z hz.1 he))
  have hQat (z : P) (hz : z∈Q) : HasFDerivAt f (nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) z := by
    rcases lt_or_eq_of_le (show 0≤z.1 from hz.2) with hn|h0
    · have hN : Q∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
        (mem_of_superset (native_hofer_CR_open_right_isOpen.mem_nhds hn)
          (fun w hw=>show 0≤w.1 from (show 0<w.1 from hw).le))
      exact (actual_native_hofer_reflection_hasFDerivWithinAt_right v D hMirror hTrace hD hz).hasFDerivAt hN
    · rw [native_hofer_source_mirror_fixed h0.symm,hComp z hz.1 h0.symm]
      exact hLat z ⟨hz.1,le_of_eq h0.symm⟩
  have hDL : EqOn (fderiv ℝ f) D L := fun z hz=>(hLat z hz).fderiv
  have hDQ : EqOn (fderiv ℝ f) (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) Q :=
    fun z hz=>(hQat z hz).fderiv
  have hDref : ContinuousOn (fun z=>D (nativeHoferSourceMirror z)) Q :=
    hDc.comp nativeHoferSourceMirror.continuous.continuousOn hm
  have hd : ContinuousOn (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) Q :=
    continuousOn_const.clm_comp (hDref.clm_comp continuousOn_const)
  have hCont : ContinuousOn (fderiv ℝ f) U :=
    native_hofer_continuousOn_from_closed_sides _ (hDc.congr hDL) (hd.congr hDQ)
  have hDiff : DifferentiableOn ℝ f U := by
    intro z hz
    have h := (native_hofer_CR_pieces_union U).symm ▸ hz
    rcases h with hl|hq
    · exact (hLat z hl).differentiableAt.differentiableWithinAt
    · exact (hQat z hq).differentiableAt.differentiableWithinAt
  have hC1 : ContDiffOn ℝ (0+1) f U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hDiff,by simp,contDiffOn_zero.mpr hCont⟩
  exact ⟨by simpa only [zero_add] using hC1,hDL,hDQ⟩

/-- Exact conditional C¹/CR reflection of a real-boundary curve for
a continuous source-dependent almost complex coefficient. Its CR
equation is only assumed on the open input side; the boundary equation
and jet compatibility are consequences of the stated hypotheses. -/
theorem actual_native_hofer_aligned_variable_real_boundary_reflection
    (v : P→W) (B : P→(W→L[ℝ]W)) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U) (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hC1 : ContDiffOn ℝ 1 v (U∩nativeHoferCRClosedLeft))
    (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft))
    (hSqu : ∀ z∈U∩nativeHoferCRClosedLeft,∀ w,B z (B z w)=-w)
    (hEdge : ∀ z∈U,z.1=0→nativeHoferBoundaryAnticommutes (B z))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,fderiv ℝ v z domainT=B z (fderiv ℝ v z domainS)) :
    let f := nativeHoferEvenOddExtension v
    let C := nativeHoferVariableCoefficientExtension B
    ContDiffOn ℝ 1 f U ∧ EqOn f v (U∩nativeHoferCRClosedLeft) ∧
      (∀ z∈U,f (nativeHoferSourceMirror z)=nativeHoferTargetConjugation (f z)) ∧
      ContinuousOn C U ∧ EqOn C B (U∩nativeHoferCRClosedLeft) ∧
      EqOn C (fun z=>nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z))) (U∩nativeHoferCRClosedRight) ∧
      (∀ z∈U,∀ w,C z (C z w)=-w) ∧
      ∀ z∈U,fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS) := by
  let f := nativeHoferEvenOddExtension v
  let C := nativeHoferVariableCoefficientExtension B
  let L := U∩nativeHoferCRClosedLeft
  let Q := U∩nativeHoferCRClosedRight
  let D := fderivWithin ℝ v L
  have hUniq : UniqueDiffOn ℝ L := by
    change UniqueDiffOn ℝ (U∩nativeHoferCRClosedLeft)
    rw [inter_comm]
    exact native_hofer_CR_closed_left_uniqueDiffOn.inter hU
  have hD (z : P) (hz : z∈L) : HasFDerivWithinAt v (D z) L z :=
    (hC1.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  have hDc : ContinuousOn D L := hC1.continuousOn_fderivWithin hUniq le_rfl
  have hCRo (z : P) (hz : z∈U∩nativeHoferCROpenLeft) : D z domainT=B z (D z domainS) := by
    have hzL : z∈L := ⟨hz.1,show z.1≤0 from (show z.1<0 from hz.2).le⟩
    have hN : L∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
      (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hz.2)
        (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
    rw [((hD z hzL).hasFDerivAt hN).fderiv.symm]
    exact hCR z hz
  have hCRc := actual_native_hofer_variable_CR_on_closed_left B D hU hB hDc hCRo
  have hJet (z : P) (hz : z∈U) (hz0 : z.1=0) : nativeHoferMirroredDerivative (D z)=D z := by
    have hzL : z∈L := ⟨hz,le_of_eq hz0⟩
    exact native_hofer_variable_CR_gives_mirror_compatibility (B z) (hSqu z hzL) (hEdge z hz hz0)
      (D z) (hCRc z hzL) (actual_native_hofer_real_trace_tangent_derivative v hU hTrace hz hz0 _ (hD z hzL))
  obtain ⟨hf,hDL,hDQ⟩ := actual_native_hofer_even_odd_C1_of_edge_jet_match v D hU hMirror hTrace hD hDc hJet
  have hCL : EqOn C B L := fun _ hz=>native_hofer_variable_coefficient_left B hz.2
  have hCQ : EqOn C (fun z=>nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z))) Q :=
    fun _ hz=>native_hofer_variable_coefficient_closed_right B hEdge hz
  have hm := native_hofer_source_mirror_maps_closed_pieces hMirror
  refine ⟨hf,fun _ hz=>native_hofer_even_odd_left v hz.2,
    fun _ hz=>native_hofer_even_odd_exact_parity v hMirror hTrace hz,
    (actual_native_hofer_variable_coefficient_continuousOn_iff B hU hMirror hB).mpr hEdge,
    hCL,hCQ,?_,?_⟩
  · intro z hz w
    change C z (C z w)=-w
    have h := (native_hofer_CR_pieces_union U).symm ▸ hz
    rcases h with hl|hq
    · rw [hCL hl]
      exact hSqu z hl w
    · rw [hCQ hq]
      exact native_hofer_reflected_coefficient_square _ (hSqu _ (hm hq)) w
  · intro z hz
    change fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS)
    have h := (native_hofer_CR_pieces_union U).symm ▸ hz
    rcases h with hl|hq
    · rw [hCL hl,show fderiv ℝ f z=D z from hDL hl]
      exact hCRc z hl
    · rw [hCQ hq,show fderiv ℝ f z=nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z)) from hDQ hq]
      exact native_hofer_mirrored_derivative_preserves_variable_CR _ _ (hCRc _ (hm hq))

#print axioms native_hofer_eqOn_closed_left_of_eqOn_open_left
#print axioms actual_native_hofer_variable_CR_on_closed_left
#print axioms actual_native_hofer_even_odd_C1_of_edge_jet_match
#print axioms actual_native_hofer_aligned_variable_real_boundary_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary

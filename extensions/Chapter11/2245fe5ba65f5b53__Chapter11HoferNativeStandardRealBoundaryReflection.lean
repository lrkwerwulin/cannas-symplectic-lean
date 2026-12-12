import CannasHarness.Chapter11HoferNativeRealBoundaryReflectionClosedHalf

/-! Genuine local C¹ real-boundary reflection for the standard
constant-coefficient CR system on a symmetric open neighborhood.
Only C¹ on the left closed half-neighborhood is required, and the
equation is given on its interior. The extension is C¹ and satisfies
the actual CR equations across the real edge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actual_native_hofer_standard_real_boundary_reflection_derivative_data
    (v : P→V×V) (D : P→(P→L[ℝ](V×V))) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hD : ∀ z∈U∩nativeHoferCRClosedLeft,HasFDerivWithinAt v (D z) (U∩nativeHoferCRClosedLeft) z)
    (hDc : ContinuousOn D (U∩nativeHoferCRClosedLeft))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,D z domainT=nativeHoferBoundaryStandardJ (D z domainS)) :
    let f := nativeHoferEvenOddExtension v
    ContDiffOn ℝ 1 f U ∧ EqOn f v (U∩nativeHoferCRClosedLeft) ∧
    (∀ z∈U,f (nativeHoferSourceMirror z)=nativeHoferTargetConjugation (f z)) ∧
    EqOn (fderiv ℝ f) D (U∩nativeHoferCRClosedLeft) ∧
    EqOn (fderiv ℝ f) (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z)))
      (U∩nativeHoferCRClosedRight) ∧
    ∀ z∈U,fderiv ℝ f z domainT=nativeHoferBoundaryStandardJ (fderiv ℝ f z domainS) := by
  let f := nativeHoferEvenOddExtension v
  let L := U∩nativeHoferCRClosedLeft
  let Q := U∩nativeHoferCRClosedRight
  have hm := native_hofer_source_mirror_maps_closed_pieces hMirror
  have hCRc := actual_native_hofer_standard_CR_on_closed_left D hU hDc hCR
  have hComp (z : P) (hz : z∈U) (hz0 : z.1=0) :
      (D z domainS).1=0 ∧ (D z domainT).2=0 := by
    have hzl : z∈L := ⟨hz,le_of_eq hz0⟩
    have ht := actual_native_hofer_real_trace_tangent_derivative v hU hTrace hz hz0 (D z) (hD z hzl)
    exact (native_hofer_mirrored_derivative_eq_iff (D z)).mp
      (native_hofer_standard_CR_gives_mirror_compatibility (D z) (hCRc z hzl) ht)
  have hLat (z : P) (hz : z∈L) : HasFDerivAt f (D z) z := by
    rcases lt_or_eq_of_le (show z.1≤0 from hz.2) with hn|he
    · have hN : L∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
        (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hn) (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
      exact (actual_native_hofer_reflection_hasFDerivWithinAt_left v D hD hz).hasFDerivAt hN
    · exact (actual_native_hofer_reflection_boundary_hasFDerivAt_iff v D hU hMirror hTrace hD hz.1 he).mpr
        (hComp z hz.1 he)
  have hQat (z : P) (hz : z∈Q) : HasFDerivAt f (nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) z := by
    rcases lt_or_eq_of_le (show 0≤z.1 from hz.2) with hn|h0
    · have hOpen : IsOpen ({x : P|0<x.1}) := isOpen_lt continuous_const continuous_fst
      have hN : Q∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
        (mem_of_superset (hOpen.mem_nhds hn) (fun w hw=>show 0≤w.1 from (show 0<w.1 from hw).le))
      exact (actual_native_hofer_reflection_hasFDerivWithinAt_right v D hMirror hTrace hD hz).hasFDerivAt hN
    · have he := h0.symm
      rw [native_hofer_source_mirror_fixed he,
        (native_hofer_mirrored_derivative_eq_iff (D z)).mpr (hComp z hz.1 he)]
      exact hLat z ⟨hz.1,le_of_eq he⟩
  have hDL : EqOn (fderiv ℝ f) D L := fun z hz=>(hLat z hz).fderiv
  have hDQ : EqOn (fderiv ℝ f) (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) Q :=
    fun z hz=>(hQat z hz).fderiv
  have hCL : ContinuousOn (fderiv ℝ f) L := hDc.congr hDL
  have hDref : ContinuousOn (fun z=>D (nativeHoferSourceMirror z)) Q :=
    hDc.comp nativeHoferSourceMirror.continuous.continuousOn hm
  have hCQ : ContinuousOn (fderiv ℝ f) Q := by
    have hd : ContinuousOn (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) Q :=
      continuousOn_const.clm_comp (hDref.clm_comp continuousOn_const)
    exact hd.congr hDQ
  have hClosedL : closure L⊆nativeHoferCRClosedLeft :=
    closure_minimal inter_subset_right native_hofer_CR_closed_left_isClosed
  have hClosedQ : closure Q⊆nativeHoferCRClosedRight :=
    closure_minimal inter_subset_right native_hofer_CR_closed_right_isClosed
  have hCover : L∪Q=U := native_hofer_CR_pieces_union U
  have hCont : ContinuousOn (fderiv ℝ f) U := by
    intro z hz
    have hl : ContinuousWithinAt (fderiv ℝ f) L z := by
      by_cases h : z∈L
      · exact hCL z h
      · exact continuousWithinAt_of_notMem_closure (fun H=>h ⟨hz,hClosedL H⟩)
    have hq : ContinuousWithinAt (fderiv ℝ f) Q z := by
      by_cases h : z∈Q
      · exact hCQ z h
      · exact continuousWithinAt_of_notMem_closure (fun H=>h ⟨hz,hClosedQ H⟩)
    rw [←hCover]
    exact hl.union hq
  have hDiff : DifferentiableOn ℝ f U := by
    intro z hz
    have h := hCover.symm ▸ hz
    rcases h with hl|hq
    · exact (hLat z hl).differentiableAt.differentiableWithinAt
    · exact (hQat z hq).differentiableAt.differentiableWithinAt
  have hC1 : ContDiffOn ℝ (0+1) f U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      ⟨hDiff,by simp,contDiffOn_zero.mpr hCont⟩
  refine ⟨by simpa only [zero_add] using hC1,fun _ hz=>native_hofer_even_odd_left v hz.2,
    fun _ hz=>native_hofer_even_odd_exact_parity v hMirror hTrace hz,hDL,hDQ,fun z hz=>?_⟩
  have h := hCover.symm ▸ hz
  rcases h with hl|hq
  · rw [hDL hl]
    exact hCRc z hl
  · rw [hDQ hq]
    exact native_hofer_mirrored_derivative_preserves_standard_CR _ (hCRc _ (hm hq))

/-- C¹ regularity on the genuine input closed half-domain with only
interior standard CR and the real trace are sufficient. In particular,
no pre-existing derivative, boundary derivative condition, or
extension to the unused side is input. -/
theorem actual_native_hofer_standard_real_boundary_reflection
    (v : P→V×V) {U : Set P} (hU : IsOpen U) (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hC1 : ContDiffOn ℝ 1 v (U∩nativeHoferCRClosedLeft))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,fderiv ℝ v z domainT=nativeHoferBoundaryStandardJ (fderiv ℝ v z domainS)) :
    let f := nativeHoferEvenOddExtension v
    let D := fderivWithin ℝ v (U∩nativeHoferCRClosedLeft)
    ContDiffOn ℝ 1 f U ∧ EqOn f v (U∩nativeHoferCRClosedLeft) ∧
    (∀ z∈U,f (nativeHoferSourceMirror z)=nativeHoferTargetConjugation (f z)) ∧
    EqOn (fderiv ℝ f) D (U∩nativeHoferCRClosedLeft) ∧
    EqOn (fderiv ℝ f) (fun z=>nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z)))
      (U∩nativeHoferCRClosedRight) ∧
    ∀ z∈U,fderiv ℝ f z domainT=nativeHoferBoundaryStandardJ (fderiv ℝ f z domainS) := by
  have huL : UniqueDiffOn ℝ (U∩nativeHoferCRClosedLeft) := by
    rw [inter_comm]
    exact native_hofer_CR_closed_left_uniqueDiffOn.inter hU
  let D := fderivWithin ℝ v (U∩nativeHoferCRClosedLeft)
  have hD (z : P) (hz : z∈U∩nativeHoferCRClosedLeft) :
      HasFDerivWithinAt v (D z) (U∩nativeHoferCRClosedLeft) z :=
    (hC1.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  have hDC : ContinuousOn D (U∩nativeHoferCRClosedLeft) := hC1.continuousOn_fderivWithin huL le_rfl
  refine actual_native_hofer_standard_real_boundary_reflection_derivative_data v D hU hMirror hTrace hD hDC ?_
  intro z hz
  have hzL : z∈U∩nativeHoferCRClosedLeft := ⟨hz.1,show z.1≤0 from (show z.1<0 from hz.2).le⟩
  have hNz : U∩nativeHoferCRClosedLeft∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
    (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hz.2) (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
  have hEq : D z=fderiv ℝ v z := ((hD z hzL).hasFDerivAt hNz).fderiv.symm
  rw [hEq]
  exact hCR z hz

#print axioms actual_native_hofer_standard_real_boundary_reflection_derivative_data
#print axioms actual_native_hofer_standard_real_boundary_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary

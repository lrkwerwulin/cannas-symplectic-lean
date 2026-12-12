import CannasHarness.Chapter11HoferNativeRealBoundaryReflectionAlgebra
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! True within derivatives of the even/odd extension on the two
closed pieces, plus exact compatibility at their common boundary.
No differentiability outside the input half-domain is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Function Set Filter
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_hofer_CR_open_left_isOpen : IsOpen nativeHoferCROpenLeft :=
  isOpen_lt continuous_fst continuous_const

theorem native_hofer_CR_closed_left_isClosed : IsClosed nativeHoferCRClosedLeft :=
  isClosed_le continuous_fst continuous_const

theorem native_hofer_CR_closed_right_isClosed : IsClosed nativeHoferCRClosedRight :=
  isClosed_le continuous_const continuous_fst

theorem native_hofer_CR_closed_left_uniqueDiffOn : UniqueDiffOn ℝ nativeHoferCRClosedLeft := by
  have he : nativeHoferCRClosedLeft=Iic (0:ℝ)×ˢ (univ:Set ℝ) := by
    ext z
    simp [nativeHoferCRClosedLeft]
  rw [he]
  exact (uniqueDiffOn_Iic (0:ℝ)).prod uniqueDiffOn_univ

theorem native_hofer_CR_closed_right_uniqueDiffOn : UniqueDiffOn ℝ nativeHoferCRClosedRight := by
  have he : nativeHoferCRClosedRight=Ici (0:ℝ)×ˢ (univ:Set ℝ) := by
    ext z
    simp [nativeHoferCRClosedRight]
  rw [he]
  exact (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ

theorem native_hofer_CR_closure_open_left : closure nativeHoferCROpenLeft=nativeHoferCRClosedLeft := by
  have he : nativeHoferCROpenLeft=Iio (0:ℝ)×ˢ (univ:Set ℝ) := by
    ext z
    simp [nativeHoferCROpenLeft]
  rw [he,closure_prod_eq,closure_Iio,closure_univ]
  ext z
  simp [nativeHoferCRClosedLeft]

theorem native_hofer_CR_pieces_union (U : Set P) :
    (U∩nativeHoferCRClosedLeft)∪(U∩nativeHoferCRClosedRight)=U := by
  ext z
  constructor
  · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
  · intro hz
    exact (le_total z.1 0).elim (fun h=>Or.inl ⟨hz,h⟩) (fun h=>Or.inr ⟨hz,h⟩)

theorem native_hofer_source_mirror_maps_closed_pieces {U : Set P}
    (hMirror : MapsTo nativeHoferSourceMirror U U) :
    MapsTo nativeHoferSourceMirror (U∩nativeHoferCRClosedRight) (U∩nativeHoferCRClosedLeft) := by
  intro z hz
  refine ⟨hMirror hz.1,?_⟩
  change -z.1≤0
  exact neg_nonpos.mpr hz.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual trace in the real plane forces its true tangential
derivative to remain real. It need not force a real-normal derivative
to vanish without the CR equation. -/
theorem actual_native_hofer_real_trace_tangent_derivative
    (v : P→V×V) {U : Set P} (hU : IsOpen U)
    (hTrace : ∀ w∈U,w.1=0→(v w).2=0) {z : P} (hz : z∈U) (hz0 : z.1=0)
    (D : P→L[ℝ](V×V)) (hD : HasFDerivWithinAt v D (U∩nativeHoferCRClosedLeft) z) :
    (D domainT).2=0 := by
  let γ := fun t : ℝ=>(z.1,t)
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hγ : HasFDerivAt γ L z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.2)
  have hN : ∀ᶠ t in 𝓝 z.2,γ t∈U := hγ.continuousAt.eventually (hU.mem_nhds hz)
  have hNL : ∀ᶠ t in 𝓝 z.2,γ t∈U∩nativeHoferCRClosedLeft :=
    hN.mono fun _ ht=>⟨ht,le_of_eq hz0⟩
  have hV : HasFDerivAt (v∘γ) (D.comp L) z.2 := hD.comp_hasFDerivAt z.2 hγ hNL
  let Q := ContinuousLinearMap.snd ℝ V V
  have hGa : HasFDerivAt (fun t=>(v (γ t)).2) (Q.comp (D.comp L)) z.2 :=
    Q.hasFDerivAt.comp z.2 hV
  have heq : (fun t=>(v (γ t)).2)=ᶠ[𝓝 z.2] (fun _ : ℝ=>(0:V)) :=
    hN.mono fun t ht=>hTrace (γ t) ht hz0
  have hGz : HasFDerivAt (fun t=>(v (γ t)).2) (0 : ℝ→L[ℝ]V) z.2 :=
    (hasFDerivAt_const (0:V) z.2).congr_of_eventuallyEq heq
  have hd := hGa.fderiv.symm.trans hGz.fderiv
  exact congrArg (fun A : ℝ→L[ℝ]V=>A 1) hd

/-- The standard equation holds at the edge from its genuine closed
half-domain continuous derivative; the edge equation is not another
assumption. -/
theorem actual_native_hofer_standard_CR_on_closed_left
    (D : P→(P→L[ℝ](V×V))) {U : Set P} (hU : IsOpen U)
    (hD : ContinuousOn D (U∩nativeHoferCRClosedLeft))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,
      D z domainT=nativeHoferBoundaryStandardJ (D z domainS)) :
    ∀ z∈U∩nativeHoferCRClosedLeft,D z domainT=nativeHoferBoundaryStandardJ (D z domainS) := by
  intro z hz
  have hzC : z∈closure nativeHoferCROpenLeft := native_hofer_CR_closure_open_left.symm ▸ hz.2
  have hFilter : 𝓝[U∩nativeHoferCROpenLeft] z=𝓝[nativeHoferCROpenLeft] z :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.1))
  letI : (𝓝[U∩nativeHoferCROpenLeft] z).NeBot :=
    hFilter.symm ▸ mem_closure_iff_nhdsWithin_neBot.mp hzC
  have hs : U∩nativeHoferCROpenLeft⊆U∩nativeHoferCRClosedLeft :=
    fun w h=>⟨h.1,show w.1≤0 from (show w.1<0 from h.2).le⟩
  have hDt : ContinuousWithinAt (fun w=>D w domainT) (U∩nativeHoferCROpenLeft) z :=
    (((hD.clm_apply continuousOn_const) z hz).mono hs)
  have hDs : ContinuousOn (fun w=>nativeHoferBoundaryStandardJ (D w domainS)) (U∩nativeHoferCRClosedLeft) :=
    nativeHoferBoundaryStandardJ.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)
  have hDc : ContinuousWithinAt (fun w=>nativeHoferBoundaryStandardJ (D w domainS)) (U∩nativeHoferCROpenLeft) z :=
    (hDs z hz).mono hs
  have hE : (fun w=>D w domainT)=ᶠ[𝓝[U∩nativeHoferCROpenLeft] z]
      (fun w=>nativeHoferBoundaryStandardJ (D w domainS)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hCR w hw
  exact tendsto_nhds_unique (hDt.congr' hE) hDc

theorem actual_native_hofer_reflection_hasFDerivWithinAt_left
    (v : P→V×V) (D : P→(P→L[ℝ](V×V))) {U : Set P}
    (hD : ∀ w∈U∩nativeHoferCRClosedLeft,HasFDerivWithinAt v (D w) (U∩nativeHoferCRClosedLeft) w)
    {z : P} (hz : z∈U∩nativeHoferCRClosedLeft) :
    HasFDerivWithinAt (nativeHoferEvenOddExtension v) (D z) (U∩nativeHoferCRClosedLeft) z :=
  (hD z hz).congr' (fun _ hw=>native_hofer_even_odd_left v hw.2) hz

theorem actual_native_hofer_reflection_hasFDerivWithinAt_right
    (v : P→V×V) (D : P→(P→L[ℝ](V×V))) {U : Set P}
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ w∈U,w.1=0→(v w).2=0)
    (hD : ∀ w∈U∩nativeHoferCRClosedLeft,HasFDerivWithinAt v (D w) (U∩nativeHoferCRClosedLeft) w)
    {z : P} (hz : z∈U∩nativeHoferCRClosedRight) :
    HasFDerivWithinAt (nativeHoferEvenOddExtension v) (nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z)))
      (U∩nativeHoferCRClosedRight) z := by
  have hm := native_hofer_source_mirror_maps_closed_pieces hMirror
  have hRem := (hD _ (hm hz)).comp z nativeHoferSourceMirror.hasFDerivAt.hasFDerivWithinAt hm
  let C : (V×V)→L[ℝ](V×V) := nativeHoferTargetConjugation
  have hG : HasFDerivWithinAt (fun w=>C (v (nativeHoferSourceMirror w)))
      (nativeHoferMirroredDerivative (D (nativeHoferSourceMirror z))) (U∩nativeHoferCRClosedRight) z :=
    C.hasFDerivAt.comp_hasFDerivWithinAt z hRem
  exact hG.congr' (fun _ hw=>native_hofer_even_odd_right v hTrace hw.1 hw.2) hz

/-- Necessary and sufficient derivative compatibility at the common
edge, given genuine within derivatives and matching boundary values. -/
theorem actual_native_hofer_reflection_boundary_hasFDerivAt_iff
    (v : P→V×V) (D : P→(P→L[ℝ](V×V))) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ w∈U,w.1=0→(v w).2=0)
    (hD : ∀ w∈U∩nativeHoferCRClosedLeft,HasFDerivWithinAt v (D w) (U∩nativeHoferCRClosedLeft) w)
    {z : P} (hz : z∈U) (hz0 : z.1=0) :
    HasFDerivAt (nativeHoferEvenOddExtension v) (D z) z ↔
      (D z domainS).1=0 ∧ (D z domainT).2=0 := by
  have hzL : z∈U∩nativeHoferCRClosedLeft := ⟨hz,le_of_eq hz0⟩
  have hzR : z∈U∩nativeHoferCRClosedRight := ⟨hz,le_of_eq hz0.symm⟩
  have hL := actual_native_hofer_reflection_hasFDerivWithinAt_left v D hD hzL
  have hR := actual_native_hofer_reflection_hasFDerivWithinAt_right v D hMirror hTrace hD hzR
  rw [native_hofer_source_mirror_fixed hz0] at hR
  rw [←native_hofer_mirrored_derivative_eq_iff (D z)]
  constructor
  · intro h
    have hUnique : UniqueDiffWithinAt ℝ (U∩nativeHoferCRClosedRight) z := by
      rw [inter_comm]
      exact (native_hofer_CR_closed_right_uniqueDiffOn z hzR.2).inter (hU.mem_nhds hz)
    exact (hR.fderivWithin hUnique).symm.trans (h.hasFDerivWithinAt.fderivWithin hUnique)
  · intro h
    rw [h] at hR
    have hBoth := hL.union hR
    rw [native_hofer_CR_pieces_union] at hBoth
    exact hBoth.hasFDerivAt (hU.mem_nhds hz)

#print axioms native_hofer_CR_closed_left_uniqueDiffOn
#print axioms native_hofer_CR_closed_right_uniqueDiffOn
#print axioms native_hofer_CR_closure_open_left
#print axioms actual_native_hofer_real_trace_tangent_derivative
#print axioms actual_native_hofer_standard_CR_on_closed_left
#print axioms actual_native_hofer_reflection_hasFDerivWithinAt_left
#print axioms actual_native_hofer_reflection_hasFDerivWithinAt_right
#print axioms actual_native_hofer_reflection_boundary_hasFDerivAt_iff
end CannasHarness.Smooth.Ch11HoferNativeBoundary

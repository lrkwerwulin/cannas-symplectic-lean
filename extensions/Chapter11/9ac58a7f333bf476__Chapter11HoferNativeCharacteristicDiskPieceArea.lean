import CannasHarness.Chapter11HoferNativeRoundDiskStokes

/-! A true round-disk filling into a single fixed planar surface.
The action of its actual oriented boundary is bounded by the
fixed absolute exterior area, with no derivative or length bound
on the parametrization. An injective oriented filling gives the
exact signed integral over its actual open image. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 570000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open Ch11HoferEnergy Ch11HoferNativeDisk Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "dens" => nativeHoferPlaneExteriorDensity
local notation "circ" => nativeHoferCircleOneFormIntegral

def nativeFixedSurfaceAbsoluteArea (B : PlaneOneCoefficients) (K : Set P) : ℝ :=
  ∫ z in K,|dens B z| ∂volume

private theorem native_model_one_form_isSmooth_of_contDiff
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) : Form.IsSmooth B := by
  intro p
  rw [inChart_model]
  exact hB.contDiffOn

private theorem native_disk_piece_pullback_density
    (B : PlaneOneCoefficients) (hB : Form.IsSmooth B) (v : P→P)
    {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (z : P) (hz : z∈U) :
    dens (Form.pullback v B) z=(fderiv ℝ v z).det*dens B (v z) := by
  have h := exteriorDerivative_pullback_onOpen v hU hv.contMDiffOn B hB z hz
  change (Form.exteriorDerivative (Form.pullback v B) z) (![domainS,domainT] : Fin 2→P)=
    (fderiv ℝ v z).det*(Form.exteriorDerivative B (v z)) ![domainS,domainT]
  rw [h,mfderiv_eq_fderiv]
  have he : (fun i=>fderiv ℝ v z (![domainS,domainT] i))=
      ![fderiv ℝ v z domainS,fderiv ℝ v z domainT] := by
    funext i
    fin_cases i <;> rfl
  change (Form.exteriorDerivative B (v z)) (fun i=>fderiv ℝ v z (![domainS,domainT] i))=_
  rw [he]
  exact native_plane_alternating_ordered_columns_det _ _

theorem native_round_piece_image_measurable
    (v : P→P) {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (r : ℝ) (hD : nativeHoferRoundClosedDisk r⊆U) (hInj : InjOn v (nativeHoferRoundDisk r)) :
    MeasurableSet (v '' nativeHoferRoundDisk r) := by
  have hDer (z : P) (hz : z∈nativeHoferRoundDisk r) :
      HasFDerivWithinAt v (fderiv ℝ v z) (nativeHoferRoundDisk r) z := by
    have h := hD (native_hofer_round_disk_subset_closed r hz)
    exact (((hv z h).contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  exact measurable_image_of_fderivWithin (native_hofer_round_disk_isOpen r).measurableSet hDer hInj

private theorem actual_globally_smooth_form_piece_image_bounds
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) (v : P→P)
    {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hInj : InjOn v (nativeHoferRoundDisk r)) :
    |circ (Form.pullback v B) r|≤∫ q in v '' nativeHoferRoundDisk r,|dens B q| ∂volume ∧
    ((∀ z∈nativeHoferRoundDisk r,0≤(fderiv ℝ v z).det) →
      circ (Form.pullback v B) r=∫ q in v '' nativeHoferRoundDisk r,dens B q ∂volume) := by
  let D := nativeHoferRoundDisk r
  let W : PlaneOneCoefficients := Form.pullback v B
  have hm : MeasurableSet D := (native_hofer_round_disk_isOpen r).measurableSet
  have hS := native_model_one_form_isSmooth_of_contDiff B hB
  have hU' (q : P) (hq : q∈D) : q∈U := hD (native_hofer_round_disk_subset_closed r hq)
  have hDer (q : P) (hq : q∈D) : HasFDerivWithinAt v (fderiv ℝ v q) D q :=
    (((hv q (hU' q hq)).contDiffAt (hU.mem_nhds (hU' q hq))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hW : ContDiffOn ℝ ∞ (show PlaneOneCoefficients from W) U :=
    fun z hz=>(actual_local_pullback_contDiffAt B hS v hU hv.contMDiffOn z hz).contDiffWithinAt
  have hSt := (actual_native_local_round_disk_stokes W hU hW r hr hD).2
  have hj (f : P→ℝ) := integral_image_eq_integral_abs_det_fderiv_smul (volume:Measure P) hm hDer hInj f
  have hd (q : P) (hq : q∈D) :
      dens W q=(fderiv ℝ v q).det*dens B (v q) :=
    native_disk_piece_pullback_density B hS v hU hv q (hU' q hq)
  constructor
  · rw [←hSt]
    calc
      _ ≤ ∫ q in D,|dens W q| ∂volume := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ:=(volume:Measure P).restrict D) (dens W))
      _=(∫ q in v '' D,|dens B q| ∂volume) := by
        refine (setIntegral_congr_fun hm (g:=fun q=>|(fderiv ℝ v q).det| • |dens B (v q)|) ?_).trans
          (hj (fun q=>|dens B q|)).symm
        intro q hq
        change |dens W q| = |(fderiv ℝ v q).det| • |dens B (v q)|
        rw [hd q hq,abs_mul,smul_eq_mul]
  · intro hPres
    rw [←hSt]
    refine (setIntegral_congr_fun hm (g:=fun q=>|(fderiv ℝ v q).det| • dens B (v q)) ?_).trans
      (hj (dens B)).symm
    intro q hq
    change dens W q=|(fderiv ℝ v q).det| • dens B (v q)
    rw [hd q hq,abs_of_nonneg (hPres q hq),smul_eq_mul]

theorem native_round_piece_local_form_image_bounds
    (B : PlaneOneCoefficients) {K V : Set P} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K⊆V) (hB : ContDiffOn ℝ ∞ B V) (v : P→P)
    {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hIm : MapsTo v (nativeHoferRoundClosedDisk r) K)
    (hInj : InjOn v (nativeHoferRoundDisk r)) :
    IntegrableOn (fun q=>|dens B q|) K volume ∧
    |circ (Form.pullback v B) r|≤nativeFixedSurfaceAbsoluteArea B K ∧
    ((∀ z∈nativeHoferRoundDisk r,0≤(fderiv ℝ v z).det) →
      circ (Form.pullback v B) r=∫ q in v '' nativeHoferRoundDisk r,dens B q ∂volume) := by
  obtain ⟨C,hC,hEq⟩ := exists_native_plane_one_form_smooth_extension_near_compact B hK hV hKV hB
  have hDC : EqOn (dens C) (dens B) K := by
    intro z hz
    exact congrArg (fun A : P [⋀^Fin 2]→L[ℝ]ℝ=>A ![domainS,domainT])
      (native_plane_form_exterior_eq_of_eventuallyEq C B z (hEq z hz))
  have hCI : IntegrableOn (fun q=>|dens C q|) K volume :=
    (native_hofer_plane_exterior_density_continuous C hC).abs.continuousOn.integrableOn_compact hK
  have hI : IntegrableOn (fun q=>|dens B q|) K volume :=
    hCI.congr_fun (fun q hq=>congrArg abs (hDC hq)) hK.isClosed.measurableSet
  have hF : circ (Form.pullback v C) r = circ (Form.pullback v B) r := by
    unfold nativeHoferCircleOneFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    let q := nativeHoferCircle r t
    let w := nativeHoferCircleVelocity r t
    let A : Fin 1→P := fun i=>mfderiv IP IP v q (![w] i)
    change C (v q) A=B (v q) A
    exact congrArg (fun B' : P [⋀^Fin 1]→L[ℝ]ℝ=>B' A)
      (hEq (v q) (hIm (native_hofer_circle_in_closed_disk r t))).eq_of_nhds
  have hmi := native_round_piece_image_measurable v hU hv r hD hInj
  have hSub : v '' nativeHoferRoundDisk r⊆K :=
    image_subset_iff.mpr (fun _ hq=>hIm (native_hofer_round_disk_subset_closed r hq))
  have hM : (∫ q in v '' nativeHoferRoundDisk r,|dens B q| ∂volume)≤nativeFixedSurfaceAbsoluteArea B K :=
    setIntegral_mono_set hI (Eventually.of_forall (fun q=>abs_nonneg (dens B q)))
      (Eventually.of_forall (fun q hq=>hSub hq))
  obtain ⟨hA,hSigned⟩ := actual_globally_smooth_form_piece_image_bounds C hC v hU hv r hr hD hInj
  refine ⟨hI,?_,?_⟩
  · rw [hF] at hA
    exact (hA.trans_eq (setIntegral_congr_fun hmi (fun q hq=>congrArg abs (hDC (hSub hq))))).trans hM
  · intro hOrient
    rw [←hF,hSigned hOrient]
    exact setIntegral_congr_fun hmi (fun q hq=>hDC (hSub hq))

#print axioms native_round_piece_image_measurable
#print axioms native_round_piece_local_form_image_bounds
end CannasHarness.Smooth.Ch11HoferCharacteristicDisk

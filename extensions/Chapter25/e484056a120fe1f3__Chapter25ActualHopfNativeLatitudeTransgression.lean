import CannasHarness.Chapter25ActualHopfNativeBaseCurvature

/-! Genuine differential transgression on the original nonpolar Hopf
latitudes. This checks the actual two cap gauges and their radian
clutching derivative against the same base curvature, without using
or claiming an integration/Stokes API. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeLatitudeTransgression
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookCylinderSphere (bookSphereHorizontal)

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace hopfUnitPhaseChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "D" => bookRoundSphereDenominator
local notation "O" => actualHopfNativeCapOverlap 1 0

def latitudeStereo (r t : ℝ) : ℂ := (r : ℂ) * anglePhase t

def actualHopfLatitudePoint (r t : ℝ) : HopfS2 :=
  actualHopfBaseCapParam 0 (latitudeStereo r t)

private theorem latitudePoint_north (r t : ℝ) : actualHopfLatitudePoint r t ∈ cap 0 :=
  (actualCapStereoInverse 0 (latitudeStereo r t)).property

private theorem latitudePoint_south {r : ℝ} (hr : 0 < r) (t : ℝ) :
    actualHopfLatitudePoint r t ∈ cap 1 := by
  have hw : latitudeStereo r t ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  rw [← actualCapStereo_source]
  change bookNorthSphereChart.symm (latitudeStereo r t) ∈ bookSouthSphereChart.source
  exact (bookNorthSphereInverse_mem_south _).2 hw

def actualHopfLatitudeOverlap (r : ℝ) (hr : 0 < r) (t : ℝ) : O :=
  ⟨actualHopfLatitudePoint r t,latitudePoint_south hr t,latitudePoint_north r t⟩

private theorem anglePhase_contDiff : ContDiff ℝ ∞ anglePhase :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem latitudeStereo_contDiff (r : ℝ) : ContDiff ℝ ∞ (latitudeStereo r) :=
  contDiff_const.mul anglePhase_contDiff

private theorem baseParam_contMDiff : ContMDiff IB IB ∞ (actualHopfBaseCapParam 0) :=
  (contMDiff_subtype_val (U := hopfCapOpen 0)).comp (actualCapStereoInverse_contMDiff 0)

private theorem latitudeOverlap_contMDiff (r : ℝ) (hr : 0 < r) :
    ContMDiff (M' := ↥O) IR IB ∞ (actualHopfLatitudeOverlap r hr) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := O)]
  exact baseParam_contMDiff.comp (latitudeStereo_contDiff r).contMDiff

private theorem latitudeStereo_normSq (r t : ℝ) :
    Complex.normSq (latitudeStereo r t) = r^2 := by
  rw [latitudeStereo,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
    anglePhase_unit,one_pow,mul_one]
  ring

private theorem latitudeStereo_angle (r t : ℝ) :
    (show ℂ from mfderiv IR IB (latitudeStereo r) t (1 : ℝ)) =
      latitudeStereo r t * Complex.I := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h₀ : HasFDerivAt (fun s : ℝ => (s : ℂ)*Complex.I) L t :=
    (Complex.ofRealCLM.hasFDerivAt (x := t)).mul_const Complex.I
  have h₁ : HasFDerivAt anglePhase (anglePhase t • L) t := h₀.cexp
  have he : (fun s : ℝ => (r : ℂ) * anglePhase s) = latitudeStereo r := rfl
  have h := h₁.const_mul (r : ℂ)
  rw [he] at h
  rw [mfderiv_eq_fderiv,h.fderiv]
  change (r : ℂ) * (anglePhase t * (Complex.I * (1 : ℂ))) = _
  rw [mul_one,latitudeStereo,mul_assoc]

private theorem latitudeStereo_radius (r t : ℝ) :
    (show ℂ from mfderiv IR IB (fun s : ℝ => latitudeStereo s t) r (1 : ℝ)) = anglePhase t := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := r)).mul_const (anglePhase t)
  change HasFDerivAt (fun s : ℝ => latitudeStereo s t) _ r at h
  rw [mfderiv_eq_fderiv,h.fderiv]
  change anglePhase t * ((1 : ℝ) : ℂ) = anglePhase t
  rw [Complex.ofReal_one,mul_one]

/-- The positive oriented latitude at stereo radius one is literally
the original equator from the accepted clutching example. -/
theorem actualHopfLatitude_one_is_equator (t : ℝ) :
    actualHopfLatitudePoint 1 t = equatorialPoint t := by
  have hc : actualCapStereo 0 (equatorialPoint t) = anglePhase t := by
    rw [actualCapStereo_formula]
    change conj (star (baseComplex (equatorialPoint t))) / ((1 + (1 : ℝ)*0 : ℝ) : ℂ) = _
    simp
    rfl
  have h := actualCapStereo_inverse_left 0 (northBase (equatorialOverlap t))
  have hn : actualCapStereo 0 (northBase (equatorialOverlap t)).val = anglePhase t := hc
  rw [hn] at h
  exact congrArg (fun b : hopfCapOpen 0 => b.val) (show
    actualCapStereoInverse 0 (latitudeStereo 1 t) = northBase (equatorialOverlap t) by
      simpa only [latitudeStereo,Complex.ofReal_one,one_mul] using h)

private theorem latitude_complex_read (r t : ℝ) :
    baseComplex (actualHopfLatitudePoint r t) =
      (bookSphereInvScale (latitudeStereo r t) : ℂ) * latitudeStereo r t :=
  bookNorthSphereInverse_horizontal (latitudeStereo r t)

/-- This is the literal original south-to-north transition, on all
positive native latitude radii, rather than an imposed phase. -/
theorem actualHopfLatitude_radian_transition (r : ℝ) (hr : 0 < r) (t : ℝ) :
    actualHopfOverlapRadianPhase 1 0 (actualHopfLatitudeOverlap r hr t) =
      Multiplicative.ofAdd (t : Radian) := by
  let b := actualHopfLatitudeOverlap r hr t
  let k := bookSphereInvScale (latitudeStereo r t) * r
  have hk : 0 < k := mul_pos (div_pos (by norm_num) (bookRoundSphereDenominator_pos _)) hr
  have hB : baseComplex b.val = (k : ℂ) * anglePhase t := by
    change baseComplex (actualHopfLatitudePoint r t) = _
    rw [latitude_complex_read,latitudeStereo,Complex.ofReal_mul,mul_assoc]
    rfl
  apply actualHopfRadianUnitPhase_injective
  apply Subtype.ext
  change (actualHopfRadianPhaseDiffeomorph (actualHopfOverlapRadianPhase 1 0 b)).val =
    (actualHopfRadianUnitPhase (Multiplicative.ofAdd (t : Radian))).val
  have hh := actualHopfNativeSouthNorthRadianPhase
    (⟨b.val,b.property.2,b.property.1⟩ : HopfOverlap)
  change (actualHopfRadianPhaseDiffeomorph (actualHopfOverlapRadianPhase 1 0 b)).val =
    baseComplex b.val / (‖baseComplex b.val‖ : ℂ) at hh
  rw [hh,hB,actualHopfRadianUnitPhase_on_real,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hk.le,anglePhase_unit,mul_one]
  change (k : ℂ) * anglePhase t / (k : ℂ) = anglePhase t
  rw [mul_comm (k : ℂ),mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')]

private theorem latitude_phase_angular (r : ℝ) (hr : 0 < r) (t : ℝ) :
    actualHopfRadianAngular (actualHopfOverlapRadianPhase 1 0 (actualHopfLatitudeOverlap r hr t))
      (mfderiv IB IR (actualHopfOverlapRadianPhase 1 0) (actualHopfLatitudeOverlap r hr t)
        (mfderiv IR IB (actualHopfLatitudeOverlap r hr) t (1 : ℝ))) = 1 := by
  let g := actualHopfOverlapRadianPhase 1 0 ∘ actualHopfLatitudeOverlap r hr
  let z := actualCapSection 0 (actualCapStereoInverse 0 (latitudeStereo r t))
  have hgF := (actualHopfOverlapRadianPhase_contMDiff 1 0).mdifferentiableAt
    (x := actualHopfLatitudeOverlap r hr t) (by simp)
  have hl := (latitudeOverlap_contMDiff r hr).mdifferentiableAt (x := t) (by simp)
  have hg : MDifferentiableAt IR IR g t := hgF.comp t hl
  have hR : MDifferentiableAt IR IT (fun h : RadianGroup => rotate h z) (g t) :=
    (actualHopfRotate_joint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have he : (fun h : RadianGroup => rotate h z) ∘ g = actualHopfRadianOrbit z := by
    funext s
    change rotate (actualHopfOverlapRadianPhase 1 0 (actualHopfLatitudeOverlap r hr s)) z = _
    rw [actualHopfLatitude_radian_transition]
    rfl
  have hD : mfderiv IR IT ((fun h : RadianGroup => rotate h z) ∘ g) t (1 : ℝ) =
      mfderiv IR IT (fun h : RadianGroup => rotate h z) (g t) (mfderiv IR IR g t (1 : ℝ)) :=
    mfderiv_comp_apply t hR hg (1 : ℝ)
  rw [he] at hD
  have hA := actualHopfConnection_along_phase z (g t) (mfderiv IR IR g t (1 : ℝ))
  have hG : rotate (g t) z = actualHopfRadianOrbit z t := congrFun he t
  have hL := mfderiv_comp_apply t hgF hl (1 : ℝ)
  change mfderiv IR IR g t (1 : ℝ) = _ at hL
  change actualHopfRadianAngular (g t) _ = 1
  rw [← hL,← hA,← hD,hG]
  exact actualHopfConnection_on_real_orbit z t 1

private def rightLat (r : ℝ) (hr : 0 < r) : ℝ → hopfCapOpen 0 :=
  actualHopfOverlapRight 1 0 ∘ actualHopfLatitudeOverlap r hr

private theorem rightLat_north_coeff (r : ℝ) (hr : 0 < r) (t : ℝ) :
    actualHopfCapPotential 0 (actualHopfOverlapRight 1 0 (actualHopfLatitudeOverlap r hr t))
      (mfderiv IB IB (actualHopfOverlapRight 1 0) (actualHopfLatitudeOverlap r hr t)
        (mfderiv IR IB (actualHopfLatitudeOverlap r hr) t (1 : ℝ))) =
      -r^2 / (1+r^2) := by
  let f := rightLat r hr
  let s := fun b : hopfCapOpen 0 => actualCapStereo 0 b.val
  have hf : (fun t : ℝ => actualCapStereoInverse 0 (latitudeStereo r t)) = f := rfl
  have hle : O ≤ hopfCapOpen 0 := fun _ h => h.2
  have hO : ContMDiff (M' := ↥(hopfCapOpen 0)) IB IB ∞ (actualHopfOverlapRight 1 0) :=
    contMDiff_inclusion hle
  have hL := (latitudeOverlap_contMDiff r hr).mdifferentiableAt (x := t) (by simp)
  have hF : ContMDiff (M' := ↥(hopfCapOpen 0)) IR IB ∞ f :=
    hO.comp (latitudeOverlap_contMDiff r hr)
  have hA := mfderiv_comp_apply t (hO.mdifferentiableAt (by simp)) hL (1 : ℝ)
  change mfderiv IR IB f t (1 : ℝ) = _ at hA
  have hS := (actualCapStereo_contMDiff 0).mdifferentiableAt (x := f t) (by simp)
  have h : mfderiv IR IB (s ∘ f) t (1 : ℝ) =
      mfderiv IB IB s (f t) (mfderiv IR IB f t (1 : ℝ)) :=
    mfderiv_comp_apply t hS (hF.mdifferentiableAt (by simp)) (1 : ℝ)
  have he : s ∘ f = latitudeStereo r := by
    rw [← hf]
    exact funext fun t => actualCapStereo_inverse_right 0 (latitudeStereo r t)
  have hs : s (f t) = latitudeStereo r t := congrFun he t
  have hW := latitudeStereo_angle r t
  rw [he] at h
  change actualHopfCapPotential 0 (f t) _ = _
  rw [← hA,actualHopfCapPotential_stereo]
  let w := latitudeStereo r t
  let v : ℂ := mfderiv IB IB s (f t) (mfderiv IR IB f t (1 : ℝ))
  have hv : v = w * Complex.I := h.symm.trans hW
  change -(conj (s (f t))*v).im / D (s (f t)) = _
  rw [hs,hv,← mul_assoc,mul_comm (conj w) w,Complex.mul_conj]
  change -((Complex.normSq w : ℂ) * Complex.I).im / D w = _
  have hx (c : ℝ) : ((c : ℂ)*Complex.I).im = c := by simp [Complex.mul_im]
  rw [hx]
  change -Complex.normSq (latitudeStereo r t) / (1+Complex.normSq (latitudeStereo r t)) = _
  rw [latitudeStereo_normSq]

def latitudeNorthCoeff (r : ℝ) : ℝ := -r^2 / (1+r^2)
def latitudeSouthCoeff (r : ℝ) : ℝ := 1 / (1+r^2)

/-- Differential clutching on the very same physical latitude tangent:
the original south and north potentials have the stated coefficients,
and the original phase angular term is +1 in radians. -/
theorem actualHopfLatitude_gauge_coefficients (r : ℝ) (hr : 0 < r) (t : ℝ) :
    let b := actualHopfLatitudeOverlap r hr t
    let v := mfderiv IR IB (actualHopfLatitudeOverlap r hr) t (1 : ℝ)
    actualHopfCapPotential 0 (actualHopfOverlapRight 1 0 b)
      (mfderiv IB IB (actualHopfOverlapRight 1 0) b v) = latitudeNorthCoeff r ∧
    actualHopfCapPotential 1 (actualHopfOverlapLeft 1 0 b)
      (mfderiv IB IB (actualHopfOverlapLeft 1 0) b v) = latitudeSouthCoeff r ∧
    actualHopfRadianAngular (actualHopfOverlapRadianPhase 1 0 b)
      (mfderiv IB IR (actualHopfOverlapRadianPhase 1 0) b v) = 1 := by
  let b := actualHopfLatitudeOverlap r hr t
  let v := mfderiv IR IB (actualHopfLatitudeOverlap r hr) t (1 : ℝ)
  have hN := rightLat_north_coeff r hr t
  have hT := latitude_phase_angular r hr t
  refine ⟨hN,?_,hT⟩
  have hS := actualHopfCapPotential_overlap 1 0 b v
  rw [hN,hT] at hS
  have hD : 1 + r^2 ≠ 0 := by positivity
  unfold latitudeSouthCoeff
  field_simp [hD] at hS ⊢
  linarith

/-- The genuine radial and angular coordinate vectors of the same
north-inverse latitude in the original base manifold. -/
def actualLatitudeRadialTangent (r t : ℝ) : TangentSpace IB (actualHopfLatitudePoint r t) :=
  mfderiv IR IB (fun s : ℝ => actualHopfLatitudePoint s t) r (1 : ℝ)

def actualLatitudeClockTangent (r t : ℝ) : TangentSpace IB (actualHopfLatitudePoint r t) :=
  mfderiv IR IB (actualHopfLatitudePoint r) t (1 : ℝ)

private theorem latitudeRadial_chart (r t : ℝ) :
    actualLatitudeRadialTangent r t =
      mfderiv IB IB (actualHopfBaseCapParam 0) (latitudeStereo r t) (anglePhase t) := by
  have hF := baseParam_contMDiff.mdifferentiableAt (x := latitudeStereo r t) (by simp)
  have hR : ContMDiff IR IB ∞ (fun s : ℝ => latitudeStereo s t) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff
  have h := mfderiv_comp_apply (f := fun s : ℝ => latitudeStereo s t)
    r hF (hR.mdifferentiableAt (by simp)) (1 : ℝ)
  let u : ℂ := mfderiv IR IB (fun s : ℝ => latitudeStereo s t) r (1 : ℝ)
  change actualLatitudeRadialTangent r t =
    mfderiv IB IB (actualHopfBaseCapParam 0) (latitudeStereo r t) u at h
  exact h.trans (congrArg (fun x : ℂ => mfderiv IB IB (actualHopfBaseCapParam 0)
    (latitudeStereo r t) x) (latitudeStereo_radius r t))

private theorem latitudeClock_chart (r t : ℝ) :
    actualLatitudeClockTangent r t =
      mfderiv IB IB (actualHopfBaseCapParam 0) (latitudeStereo r t) (latitudeStereo r t * Complex.I) := by
  have hF := baseParam_contMDiff.mdifferentiableAt (x := latitudeStereo r t) (by simp)
  have hR := (latitudeStereo_contDiff r).contMDiff.mdifferentiableAt (x := t) (by simp)
  have h := mfderiv_comp_apply (f := latitudeStereo r) t hF hR (1 : ℝ)
  let u : ℂ := mfderiv IR IB (latitudeStereo r) t (1 : ℝ)
  change actualLatitudeClockTangent r t =
    mfderiv IB IB (actualHopfBaseCapParam 0) (latitudeStereo r t) u at h
  exact h.trans (congrArg (fun x : ℂ => mfderiv IB IB (actualHopfBaseCapParam 0)
    (latitudeStereo r t) x) (latitudeStereo_angle r t))

/-- On the actual radial/positive-clock pair of the cap coordinates, β
has the original signed density. This is not a measure integral. -/
theorem actualHopfLatitudeCurvature_radial_clock (r t : ℝ) :
    actualHopfBaseCurvature (actualHopfLatitudePoint r t)
      (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t) =
      -2*r / (1+r^2)^2 := by
  let w := latitudeStereo r t
  let e := anglePhase t
  have h := actualHopfBaseCurvature_stereo 0 w e (w*Complex.I)
  have hEq : actualHopfBaseCurvature (actualHopfLatitudePoint r t)
      (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t) =
      actualHopfStereoCurvature w e (w*Complex.I) :=
    (congrArg₂ (fun U V : ℂ => actualHopfBaseCurvature (actualHopfLatitudePoint r t) U V)
      (latitudeRadial_chart r t) (latitudeClock_chart r t)).trans h
  rw [hEq,actualHopfStereoCurvature_is_exterior,actualHopfStereoExterior_formula]
  have hΩ : complexOrientedPairing e (w*Complex.I) = r := by
    change (conj e*(w*Complex.I)).im = r
    have h' : conj e*w = (r : ℂ)*(e*conj e) := by
      change conj e*((r : ℂ)*e) = _
      ring
    rw [← mul_assoc,h',Complex.mul_conj,Complex.normSq_eq_norm_sq,anglePhase_unit]
    simp [Complex.mul_im]
  rw [hΩ]
  change -2*r / (1+Complex.normSq (latitudeStereo r t))^2 = _
  rw [latitudeStereo_normSq]

/-- Both actual gauge coefficients have radial derivative equal to
the same literal β density. No appeal to Stokes or to integration. -/
theorem actualHopfLatitude_radial_transgression (r t : ℝ) :
    HasDerivAt latitudeNorthCoeff
      (actualHopfBaseCurvature (actualHopfLatitudePoint r t)
        (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t)) r ∧
    HasDerivAt latitudeSouthCoeff
      (actualHopfBaseCurvature (actualHopfLatitudePoint r t)
        (actualLatitudeRadialTangent r t) (actualLatitudeClockTangent r t)) r := by
  rw [actualHopfLatitudeCurvature_radial_clock]
  have hD : HasDerivAt (fun s : ℝ => 1+s^2) (2*r) r := by
    simpa [pow_one] using (((hasDerivAt_id r).pow 2).const_add 1)
  have hI : HasDerivAt latitudeSouthCoeff (-2*r/(1+r^2)^2) r := by
    have hp : 1+r^2 ≠ 0 := by positivity
    have hE : latitudeSouthCoeff = (fun s : ℝ => 1+s^2)⁻¹ := by
      funext s
      exact one_div (1+s^2)
    rw [hE]
    simpa only [neg_mul] using hD.inv hp
  have he : latitudeNorthCoeff = (fun s => latitudeSouthCoeff s - (1 : ℝ)) := by
    funext s
    have hp : 1+s^2 ≠ 0 := by positivity
    unfold latitudeNorthCoeff latitudeSouthCoeff
    field_simp [hp]
    ring
  exact ⟨he.symm ▸ hI.sub_const 1,hI⟩

#print axioms actualHopfLatitude_one_is_equator
#print axioms actualHopfLatitude_radian_transition
#print axioms actualHopfLatitude_gauge_coefficients
#print axioms actualHopfLatitudeCurvature_radial_clock
#print axioms actualHopfLatitude_radial_transgression
end CannasHarness.Chapter25ActualHopfNativeLatitudeTransgression

import CannasHarness.CodexAIGCChapter30NativePolarAnnulusIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Carry the genuine signed annulus integral into the actual compact
oriented chart integral, for a specified correction supported in one
chart and matching the linear local model there. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000

noncomputable section
open scoped ContDiff Manifold Topology Interval
open Set Filter MeasureTheory ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.CompactEuclideanStokes

namespace CannasHarness.Smooth.NativeCutoffStokes

/-- The actual positive standard coordinate identification, from
the Pi model used by the compact integral to the complex plane. -/
def nativePlaneCoordComplex : Coordinates 1 ≃L[ℝ] ℂ :=
  Complex.basisOneI.equivFun.symm.toContinuousLinearEquiv

theorem nativePlaneCoordComplex_measurableEquiv :
    (nativePlaneCoordComplex : Coordinates 1 → ℂ) = Complex.measurableEquivPi.symm := rfl

private theorem nativePlaneCoordComplex_frame (i : Fin 2) :
    nativePlaneCoordComplex (Pi.basisFun ℝ (Fin 2) i) = nativeComplexFrame i := by
  rw [nativePlaneCoordComplex_measurableEquiv, Complex.measurableEquivPi_symm_apply]
  fin_cases i
  · change (Pi.basisFun ℝ (Fin 2) 0 : Fin 2 → ℝ) 0 +
        ((Pi.basisFun ℝ (Fin 2) 0 : Fin 2 → ℝ) 1 : ℂ) * Complex.I = nativeComplexFrame 0
    simp [nativeComplexFrame, Pi.basisFun_apply]
  · change (Pi.basisFun ℝ (Fin 2) 1 : Fin 2 → ℝ) 0 +
        ((Pi.basisFun ℝ (Fin 2) 1 : Fin 2 → ℝ) 1 : ℂ) * Complex.I = nativeComplexFrame 1
    simp [nativeComplexFrame, Pi.basisFun_apply]

/-- The literal standard-coordinate annulus used as integration domain
in the compact carrier's chart. -/
def nativeStandardAnnulus (ε : ℝ) : Set (Coordinates 1) :=
  nativePlaneCoordComplex ⁻¹' nativeComplexAnnulus ε

theorem nativeStandardAnnulus_isOpen (ε : ℝ) : IsOpen (nativeStandardAnnulus ε) :=
  (isOpen_Ioo.preimage continuous_norm).preimage nativePlaneCoordComplex.continuous

/-- The chart's actual two-form representing the zero-extended
moving-plane local model under the standard linear identification. -/
def nativeCartesianChartModel {w : ℤ} (A : Form ℂ (NativeLinearWeightMoving w) 2)
    (x : Coordinates 1) : NativeAlt (Coordinates 1) 2 :=
  (show NativeAlt ℂ 2 from nativeOpenFormExtend (nativeWeightAction w).movingLocus A
    (nativePlaneCoordComplex x)).compContinuousLinearMap nativePlaneCoordComplex.toContinuousLinearMap

theorem nativeCartesianChartModel_eval {w : ℤ} (A : Form ℂ (NativeLinearWeightMoving w) 2)
    (x : Coordinates 1) :
    nativeCartesianChartModel A x (Pi.basisFun ℝ (Fin 2)) =
      nativePlaneCartesianCoefficient A (nativePlaneCoordComplex x) := by
  let T : NativeAlt ℂ 2 := nativeOpenFormExtend (nativeWeightAction w).movingLocus A
    (nativePlaneCoordComplex x)
  change T (fun i => nativePlaneCoordComplex (Pi.basisFun ℝ (Fin 2) i)) =
    T nativeComplexFrame
  exact congrArg T (funext nativePlaneCoordComplex_frame)

theorem nativeStandardAnnulus_CartesianIntegral {w : ℤ}
    (A : Form ℂ (NativeLinearWeightMoving w) 2) (ε : ℝ) :
    (∫ x in nativeStandardAnnulus ε, nativeCartesianChartModel A x (Pi.basisFun ℝ (Fin 2))) =
      ∫ z in nativeComplexAnnulus ε, nativePlaneCartesianCoefficient A z := by
  simp_rw [nativeCartesianChartModel_eval]
  unfold nativeStandardAnnulus
  rw [nativePlaneCoordComplex_measurableEquiv]
  exact Complex.volume_preserving_equiv_pi.symm.setIntegral_preimage_emb
    Complex.measurableEquivPi.symm.measurableEmbedding (nativePlaneCartesianCoefficient A)
      (nativeComplexAnnulus ε)


/-- A genuine smooth flat profile for the annulus cutoff. -/
def nativeFlatAnnulusProfile (r : ℝ) : ℝ := Real.smoothTransition (r-1)

theorem nativeFlatAnnulusProfile_smooth : ContDiff ℝ ∞ nativeFlatAnnulusProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem nativeFlatAnnulusProfile_eq_zero {r : ℝ} (h : r ≤ 1) :
    nativeFlatAnnulusProfile r = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem nativeFlatAnnulusProfile_eq_one {r : ℝ} (h : 2 ≤ r) :
    nativeFlatAnnulusProfile r = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem nativeFlatAnnulusProfile_deriv_off (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) :
    deriv nativeFlatAnnulusProfile r = 0 := by
  let S : Set ℝ := {u | deriv nativeFlatAnnulusProfile u = 0}
  have hS : IsClosed S :=
    isClosed_eq (nativeFlatAnnulusProfile_smooth.continuous_deriv (by simp)) continuous_const
  have hleft : Iio (1:ℝ) ⊆ S := by
    intro x hx
    have he : nativeFlatAnnulusProfile =ᶠ[𝓝 x] (fun _ : ℝ => (0:ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx)
        (fun _ h => nativeFlatAnnulusProfile_eq_zero (le_of_lt h))
    exact he.deriv_eq.trans (deriv_const x 0)
  have hright : Ioi (2:ℝ) ⊆ S := by
    intro x hx
    have he : nativeFlatAnnulusProfile =ᶠ[𝓝 x] (fun _ : ℝ => (1:ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
        (fun _ h => nativeFlatAnnulusProfile_eq_one (le_of_lt h))
    exact he.deriv_eq.trans (deriv_const x 1)
  by_cases h : r ≤ 1
  · exact closure_minimal hleft hS (by rwa [closure_Iio])
  · apply closure_minimal hright hS
    rw [closure_Ioi]
    exact le_of_not_gt (fun h2 => hr ⟨lt_of_not_ge h,h2⟩)

theorem nativeCartesianChartModel_scaled_off {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hflat : ∀ r ∉ Ioo (1:ℝ) 2, deriv φ r = 0)
    (x : Coordinates 1) (hx : x ∉ nativeStandardAnnulus ε) :
    nativeCartesianChartModel (nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))) x = 0 := by
  let b := Pi.basisFun ℝ (Fin 2)
  let P := nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))
  let A : NativeAlt (Coordinates 1) 2 := nativeCartesianChartModel P x
  have hz : A b = 0 := (nativeCartesianChartModel_eval P x).trans
    (nativePlaneRadialCorrection_scaled_off hε w hw θ μ φ hφ hflat
      (nativePlaneCoordComplex x) hx)
  have hA := AlternatingMap.eq_smul_basis_det b A.toAlternatingMap
  change A = 0
  apply ContinuousAlternatingMap.ext
  intro v
  have H := DFunLike.congr_fun hA v
  change A v = A b * b.det v at H
  rw [hz,zero_mul] at H
  exact H

section Compact
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates 1) M] [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- Compare an actual compact top form to one genuine linear-model
annulus in one specified chart. Its compact support in the chart and the
actual local tensor identification are explicit hypotheses. -/
theorem nativeCompact_singleChart_annulus {w : ℤ} (A₀ : Form ℂ (NativeLinearWeightMoving w) 2)
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M) (p : M) (ε : ℝ)
    (A : Form (Coordinates 1) M 2) (hA : A.IsSmooth)
    {K : Set M} (hK : IsCompact K) (hsub : K ⊆ (chartAt (Coordinates 1) p).source)
    (hzero : ∀ x ∉ K, A x = 0)
    (hbox : nativeStandardAnnulus ε ⊆ (chartAt (Coordinates 1) p).target)
    (hmodel : ∀ x ∈ nativeStandardAnnulus ε, Form.inChart A p x = nativeCartesianChartModel A₀ x)
    (hcut : ∀ x ∈ (chartAt (Coordinates 1) p).target,
      x ∉ nativeStandardAnnulus ε → Form.inChart A p x = 0) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) A =
      ∫ z in nativeComplexAnnulus ε, nativePlaneCartesianCoefficient A₀ z := by
  let e := chartAt (Coordinates 1) p
  let b := Pi.basisFun ℝ (Fin 2)
  let S := nativeStandardAnnulus ε
  have hS := (nativeStandardAnnulus_isOpen ε).measurableSet
  let f := topFormCoefficient b A p
  let g : Coordinates 1 → ℝ := fun x => nativeCartesianChartModel A₀ x b
  have he : ∀ x ∈ e.target, f x = S.indicator g x := by
    intro x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact congrArg (fun α : NativeAlt (Coordinates 1) 2 => α b) (hmodel x h)
    · rw [indicator_of_notMem h]
      exact congrArg (fun α : NativeAlt (Coordinates 1) 2 => α b) (hcut x hx h)
  rw [compactTopIntegral_eq_singleChart volume b ho A hA p hK hsub hzero]
  change (∫ x in e.target, f x) = _
  rw [setIntegral_congr_fun e.open_target.measurableSet he, setIntegral_indicator hS,
    inter_eq_right.mpr hbox]
  exact nativeStandardAnnulus_CartesianIntegral A₀ ε

/-- The actual compact single-chart annular correction equals the already
computed signed integral kernel, in the specified linear weight chart. -/
theorem nativeCompact_singleChart_weightedAnnulus {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (hμ : Continuous μ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M) (p : M)
    (A : Form (Coordinates 1) M 2) (hA : A.IsSmooth)
    {K : Set M} (hK : IsCompact K) (hsub : K ⊆ (chartAt (Coordinates 1) p).source)
    (hzero : ∀ x ∉ K, A x = 0)
    (hbox : nativeStandardAnnulus ε ⊆ (chartAt (Coordinates 1) p).target)
    (hmodel : ∀ x ∈ nativeStandardAnnulus ε, Form.inChart A p x =
      nativeCartesianChartModel (nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))) x)
    (hcut : ∀ x ∈ (chartAt (Coordinates 1) p).target,
      x ∉ nativeStandardAnnulus ε → Form.inChart A p x = 0) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) A =
      nativeWeightedAnnulusKernel w μ φ ε := by
  exact (nativeCompact_singleChart_annulus _ ho p ε A hA hK hsub hzero hbox hmodel hcut).trans
    (nativePlaneRadialCorrection_scaled_annulus hε w hw θ μ hμ φ hφ)

/-- The exact compact-chart residue limit for a family of corrections
with supplied genuine support and local model on sufficiently small annuli.
Not a claimed construction of an equivariant fixed-point chart. -/
theorem nativeCompact_singleChart_weightedResidue
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (hμ : Continuous μ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (h1 : φ 1 = 0) (h2 : φ 2 = 1) (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M)
    (p : M) (A : ℝ → Form (Coordinates 1) M 2)
    (hlocal : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (A ε).IsSmooth ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ (chartAt (Coordinates 1) p).source ∧ (∀ x ∉ K, A ε x = 0)) ∧
      (nativeStandardAnnulus ε ⊆ (chartAt (Coordinates 1) p).target) ∧
      (∀ x ∈ nativeStandardAnnulus ε, Form.inChart (A ε) p x =
        nativeCartesianChartModel (nativePlaneRadialCorrection w θ μ (fun r => φ (r/ε))) x) ∧
      (∀ x ∈ (chartAt (Coordinates 1) p).target,
        x ∉ nativeStandardAnnulus ε → Form.inChart (A ε) p x = 0)) :
    Tendsto (fun ε => compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) (A ε)) (𝓝[>] (0:ℝ))
      (𝓝 (-(2*Real.pi)*μ 0/(w:ℝ))) := by
  have ht := nativeWeightedAnnulusKernel_tendsto w μ hμ φ (hφ.of_le (by simp)) h1 h2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hlocal] with ε hε H
  rcases H with ⟨hA,⟨K,hK,hsub,hzero⟩,hbox,hmodel,hcut⟩
  exact (nativeCompact_singleChart_weightedAnnulus hε w hw θ μ hμ φ hφ ho p (A ε)
    hA hK hsub hzero hbox hmodel hcut).symm


/-- For the explicit flat profile, vanishing outside the model annulus
is a theorem, not an added assumption. The compact integral still refers
to a genuinely supported, modeled compact-chart correction. -/
theorem nativeCompact_singleChart_flatWeightedAnnulus {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (hw : w ≠ 0) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (hμ : Continuous μ)
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin 2)) M) (p : M)
    (A : Form (Coordinates 1) M 2) (hA : A.IsSmooth)
    {K : Set M} (hK : IsCompact K) (hsub : K ⊆ (chartAt (Coordinates 1) p).source)
    (hzero : ∀ x ∉ K, A x = 0)
    (hbox : nativeStandardAnnulus ε ⊆ (chartAt (Coordinates 1) p).target)
    (hmodel : ∀ x ∈ (chartAt (Coordinates 1) p).target, Form.inChart A p x =
      nativeCartesianChartModel
        (nativePlaneRadialCorrection w θ μ (fun r => nativeFlatAnnulusProfile (r/ε))) x) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin 2)) A =
      nativeWeightedAnnulusKernel w μ nativeFlatAnnulusProfile ε := by
  exact nativeCompact_singleChart_weightedAnnulus hε w hw θ μ hμ
    nativeFlatAnnulusProfile nativeFlatAnnulusProfile_smooth ho p A hA hK hsub hzero hbox
    (fun x hx => hmodel x (hbox hx)) (fun x hx h' => (hmodel x hx).trans
      (nativeCartesianChartModel_scaled_off hε w hw θ μ nativeFlatAnnulusProfile
        nativeFlatAnnulusProfile_smooth nativeFlatAnnulusProfile_deriv_off x h'))

end Compact
end CannasHarness.Smooth.NativeCutoffStokes

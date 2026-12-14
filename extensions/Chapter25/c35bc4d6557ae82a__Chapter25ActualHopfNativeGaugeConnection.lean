import CannasHarness.Chapter25ActualHopfNativeGaugeClassification

/-! The original round Hopf connection transforms by inverse pullback
under the native gauge diffeomorphisms. The correction is the pullback of
the genuine radian angular form, defined without a global angle lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open Set Function Complex ComplexConjugate Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IRT" => ModelWithCorners.prod IR IT
local notation "IRR" => ModelWithCorners.prod IR IR

private def relativePhaseIm (g h : RadianGroup) : ℝ :=
  (conj (actualHopfRadianUnitPhase g).val * (actualHopfRadianUnitPhase h).val).im

private theorem relativePhaseIm_contMDiff (g : RadianGroup) :
    ContMDiff IR IR ∞ (relativePhaseIm g) := by
  let u := (actualHopfRadianUnitPhase g).val
  have hS : ContMDiff IR IB ∞ (fun h : RadianGroup => (actualHopfRadianUnitPhase h).val) :=
    actualHopfRadianGroup_scalar_contMDiff
  have hC : ContDiff ℝ ∞ (fun z : ℂ => (conj u * z).im) :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact hC.contMDiff.comp hS

private theorem phase_mul (g h : RadianGroup) :
    (actualHopfRadianUnitPhase (g*h)).val =
      (actualHopfRadianUnitPhase g).val * (actualHopfRadianUnitPhase h).val :=
  actualHopfRadianPhaseDiffeomorph_mul g h

private theorem phase_inv (g : RadianGroup) :
    (actualHopfRadianUnitPhase g⁻¹).val = conj (actualHopfRadianUnitPhase g).val :=
  congrArg (fun u : UnitPhase => u.val) (actualHopfRadianPhaseDiffeomorph_inv g)

private theorem relativePhaseIm_left (k g : RadianGroup) :
    relativePhaseIm (k*g) ∘ (fun h : RadianGroup => k*h) = relativePhaseIm g := by
  funext h
  change (conj (actualHopfRadianUnitPhase (k*g)).val *
      (actualHopfRadianUnitPhase (k*h)).val).im = relativePhaseIm g h
  rw [phase_mul,phase_mul,map_mul]
  let u := (actualHopfRadianUnitPhase k).val
  let v := (actualHopfRadianUnitPhase g).val
  let w := (actualHopfRadianUnitPhase h).val
  change ((conj u * conj v) * (u*w)).im = (conj v*w).im
  have hu : u*conj u = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change (↑(‖(actualHopfRadianUnitPhase k).val‖ ^ 2) : ℂ) = 1
    rw [(actualHopfRadianUnitPhase k).property,one_pow,Complex.ofReal_one]
  rw [show (conj u*conj v)*(u*w) = (u*conj u)*(conj v*w) by ring,hu,one_mul]

/-- The previously defined angular covector is left invariant on the
literal original radian Lie group. -/
theorem actualHopfRadianAngular_left_mul (k g : RadianGroup) (v : TangentSpace IR g) :
    actualHopfRadianAngular (k*g)
      (mfderiv IR IR (fun h : RadianGroup => k*h) g v) = actualHopfRadianAngular g v := by
  have hK : ContMDiff IR IR ∞ (fun h : RadianGroup => k*h) :=
    actualHopfRadianGroup_mul_contMDiff.comp
      (show ContMDiff IR IRR ∞ (fun h : RadianGroup => (k,h)) from
        contMDiff_const.prodMk contMDiff_id)
  have hD := mfderiv_comp_apply g
    ((relativePhaseIm_contMDiff (k*g)).mdifferentiableAt (by simp))
    (hK.mdifferentiableAt (by simp)) v
  rw [relativePhaseIm_left k g] at hD
  exact hD.symm

private theorem relativePhaseIm_inv (g : RadianGroup) :
    relativePhaseIm g⁻¹ ∘ (fun h : RadianGroup => h⁻¹) = -relativePhaseIm g := by
  funext h
  change (conj (actualHopfRadianUnitPhase g⁻¹).val *
      (actualHopfRadianUnitPhase h⁻¹).val).im = -relativePhaseIm g h
  rw [phase_inv,phase_inv,← map_mul,Complex.conj_im]
  rfl

/-- The true Lie group inverse pulls the same angular covector back
to its negative. No global branch of a logarithm is used. -/
theorem actualHopfRadianAngular_inv (g : RadianGroup) (v : TangentSpace IR g) :
    actualHopfRadianAngular g⁻¹
      (mfderiv IR IR (fun h : RadianGroup => h⁻¹) g v) =
    -actualHopfRadianAngular g v := by
  have hI := actualHopfRadianGroup_inv_contMDiff.mdifferentiableAt (x := g) (by simp)
  have hD := mfderiv_comp_apply g
    ((relativePhaseIm_contMDiff g⁻¹).mdifferentiableAt (by simp)) hI v
  rw [relativePhaseIm_inv g,mfderiv_neg] at hD
  exact hD.symm

private def radianClock (t : ℝ) : RadianGroup :=
  Multiplicative.ofAdd (t : Radian)

private def radianWindow (a : ℝ) : OpenPartialHomeomorph ℝ RadianGroup :=
  actualCircleWindow (2 * Real.pi) Real.two_pi_pos a

private theorem radianWindow_mem (a : ℝ) :
    (radianWindow a).symm ∈ IsManifold.maximalAtlas IR ∞ RadianGroup :=
  IsManifold.subset_maximalAtlas (actualAddCircleWindow_mem_atlas (2 * Real.pi) Real.two_pi_pos a)

private theorem radianClock_contMDiff : ContMDiff IR IR ∞ radianClock := by
  intro t
  let a : ℝ := t - Real.pi
  have ht : t ∈ (radianWindow a).source := by
    change t ∈ (actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).source
    rw [actualCircleWindow_source]
    constructor <;> dsimp [a] <;> linarith [Real.pi_pos]
  exact contMDiffAt_symm_of_mem_maximalAtlas (radianWindow_mem a) ht

/-- Normalization by the literal covering clock t ↦ [t]: its pullback
of the angular covector is dt, with no factor of 2π. -/
theorem actualHopfRadianAngular_on_real_clock (t a : ℝ) :
    actualHopfRadianAngular (Multiplicative.ofAdd (t : Radian))
      (mfderiv IR IR (fun s : ℝ => Multiplicative.ofAdd (s : Radian)) t a) = a := by
  let z := actualCapSection 0 (actualCapStereoInverse 0 0)
  let r : RadianGroup → HopfS3 := fun g => rotate g z
  have hR : ContMDiff IR IT ∞ r :=
    actualHopfRotate_joint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hD := mfderiv_comp_apply t (hR.mdifferentiableAt (x := radianClock t) (by simp))
    (radianClock_contMDiff.mdifferentiableAt (x := t) (by simp)) a
  change mfderiv IR IT (actualHopfRadianOrbit z) t a =
    mfderiv IR IT r (radianClock t) (mfderiv IR IR radianClock t a) at hD
  have h := actualHopfConnection_along_phase z (radianClock t) (mfderiv IR IR radianClock t a)
  change actualHopfConnection (actualHopfRadianOrbit z t)
    (mfderiv IR IT r (radianClock t) (mfderiv IR IR radianClock t a)) = _ at h
  rw [← hD] at h
  exact h.symm.trans (actualHopfConnection_on_real_orbit z t a)

/-- The native real base covector h*θ for an arbitrary, globally
defined circle-valued gauge. There is no chosen real angle. -/
def actualHopfGaugeBaseAngular (f : HopfS2 → RadianGroup) (b : HopfS2) :
    TangentSpace IB b →L[ℝ] ℝ :=
  (actualHopfRadianAngular (f b)).comp (mfderiv IB IR f b)

/-- On every genuine original angular window, h*θ is the differential
of the local angle. The statement does not choose one angle on the whole base. -/
theorem actualHopfGaugeBaseAngular_on_window (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (b : HopfS2) (a : ℝ)
    (hb : f b ∈ (actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).target)
    (v : TangentSpace IB b) :
    actualHopfGaugeBaseAngular f b v = mfderiv IB IR
      ((actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).symm ∘ f) b v := by
  let e := radianWindow a
  let θ : HopfS2 → ℝ := e.symm ∘ f
  have hb' : f b ∈ e.target := hb
  have hθ : ContMDiffAt IB IR ∞ θ b :=
    (contMDiffAt_of_mem_maximalAtlas (radianWindow_mem a) hb').comp b hf.contMDiffAt
  have hB : radianClock (θ b) = f b := e.right_inv hb'
  have he : radianClock ∘ θ =ᶠ[𝓝 b] f := by
    filter_upwards [hf.continuous.continuousAt (e.open_target.mem_nhds hb')] with x hx
    exact e.right_inv hx
  have hR : MDifferentiableAt IR IR radianClock (θ b) :=
    radianClock_contMDiff.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IB IR θ b := hθ.mdifferentiableAt (by simp)
  have hD := mfderiv_comp_apply (f := θ) (g := radianClock) b hR hL v
  have heD : mfderiv IB IR (radianClock ∘ θ) b = mfderiv IB IR f b := he.mfderiv_eq
  rw [heD] at hD
  let U : ℝ := mfderiv IR IR radianClock (θ b) (mfderiv IB IR θ b v)
  change actualHopfRadianAngular (f b) (mfderiv IB IR f b v) = mfderiv IB IR θ b v
  calc
    _ = actualHopfRadianAngular (f b) U :=
      congrArg (fun u : ℝ => actualHopfRadianAngular (f b) u) hD
    _ = actualHopfRadianAngular (radianClock (θ b)) U :=
      congrArg (fun p : RadianGroup => actualHopfRadianAngular p U) hB.symm
    _ = _ := actualHopfRadianAngular_on_real_clock (θ b) (mfderiv IB IR θ b v)

/-- Every point of the literal base has a native local branch for the gauge correction;
the global covector itself uses none of these choices. -/
theorem actualHopfGaugeBaseAngular_exists_window (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (b : HopfS2) :
    ∃ a : ℝ, f b ∈ (actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).target ∧
      ContMDiffAt IB IR ∞ ((actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).symm ∘ f) b ∧
      ∀ v : TangentSpace IB b, actualHopfGaugeBaseAngular f b v =
        mfderiv IB IR ((actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).symm ∘ f) b v := by
  let a := Quotient.out (Multiplicative.toAdd (f b)) - (2 * Real.pi) / 2
  have hb : f b ∈ (radianWindow a).target := mem_chart_source ℝ (f b)
  exact ⟨a, hb, (contMDiffAt_of_mem_maximalAtlas (radianWindow_mem a) hb).comp b hf.contMDiffAt,
    actualHopfGaugeBaseAngular_on_window f hf b a hb⟩

theorem actualHopfGaugeBaseAngular_inv (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (b : HopfS2) (v : TangentSpace IB b) :
    actualHopfGaugeBaseAngular (fun y => (f y)⁻¹) b v =
    -actualHopfGaugeBaseAngular f b v := by
  change actualHopfRadianAngular (f b)⁻¹
    (mfderiv IB IR ((fun h : RadianGroup => h⁻¹) ∘ f) b v) = _
  rw [mfderiv_comp_apply b
    (actualHopfRadianGroup_inv_contMDiff.mdifferentiableAt (x := f b) (by simp))
    (hf.mdifferentiableAt (x := b) (by simp))]
  exact actualHopfRadianAngular_inv (f b) (mfderiv IB IR f b v)

/-- The same original normalized connection α, pulled back as an
actual continuous linear covector at each point of the original S³. -/
def actualHopfGaugePullbackAlpha (F : HopfS3 → HopfS3) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] ℝ :=
  (actualHopfConnection (F z)).comp (mfderiv IT IT F z)

theorem actualHopfGaugeAlpha_forward (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (z : HopfS3) :
    actualHopfGaugePullbackAlpha (actualHopfGaugeDiffeomorph f hf) z =
      actualHopfConnection z + (actualHopfGaugeBaseAngular f (actualHopfRound z)).comp
        (mfderiv IT IB actualHopfRound z) := by
  apply ContinuousLinearMap.ext
  intro v
  let g := f ∘ actualHopfRound
  let R : RadianGroup × HopfS3 → HopfS3 := fun p => rotate p.1 p.2
  have hR : MDifferentiableAt IRT IT R (g z,z) :=
    actualHopfRotate_joint_contMDiff.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IT IR g z :=
    (hf.comp actualHopfRound_contMDiff).mdifferentiableAt (by simp)
  have hId : MDifferentiableAt IT IT (fun x : HopfS3 => x) z := mdifferentiableAt_id
  have hP : MDifferentiableAt IT IRT (fun x : HopfS3 => (g x,x)) z := hG.prodMk hId
  have hD := mfderiv_comp_apply (f := fun x : HopfS3 => (g x,x)) (g := R) z hR hP v
  have hPlinear : mfderiv IT IRT (fun x : HopfS3 => (g x,x)) z =
      (mfderiv IT IR g z).prod (mfderiv IT IT (fun x : HopfS3 => x) z) :=
    mfderiv_prodMk hG hId
  have hIdLinear : mfderiv IT IT (fun x : HopfS3 => x) z =
      ContinuousLinearMap.id ℝ (TangentSpace IT z) := mfderiv_id
  have hPv : mfderiv IT IRT (fun x : HopfS3 => (g x,x)) z v =
      (mfderiv IT IR g z v,v) :=
    calc
      _ = ((mfderiv IT IR g z).prod (mfderiv IT IT (fun x : HopfS3 => x) z)) v :=
        congrArg (fun L : TangentSpace IT z →L[ℝ] TangentSpace IRT (g z,z) => L v) hPlinear
      _ = ((mfderiv IT IR g z).prod (ContinuousLinearMap.id ℝ (TangentSpace IT z))) v :=
        congrArg (fun L : TangentSpace IT z →L[ℝ] TangentSpace IT z =>
          ((mfderiv IT IR g z).prod L) v) hIdLinear
      _ = _ := rfl
  have hD' : mfderiv IT IT (R ∘ fun x : HopfS3 => (g x,x)) z v =
      mfderiv IRT IT R (g z,z) (mfderiv IT IR g z v,v) :=
    hD.trans (congrArg (mfderiv IRT IT R (g z,z)) hPv)
  change actualHopfConnection (rotate (g z) z)
      (mfderiv IT IT (R ∘ fun x : HopfS3 => (g x,x)) z v) =
    actualHopfConnection z v +
      actualHopfRadianAngular (g z) (mfderiv IB IR f (actualHopfRound z)
        (mfderiv IT IB actualHopfRound z v))
  have hF : MDifferentiableAt IB IR f (actualHopfRound z) := hf.mdifferentiableAt (by simp)
  have hPi : MDifferentiableAt IT IB actualHopfRound z :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hComp := mfderiv_comp_apply (f := actualHopfRound) (g := f) z hF hPi v
  calc
    _ = actualHopfConnection (rotate (g z) z)
        (mfderiv IRT IT R (g z,z) (mfderiv IT IR g z v,v)) :=
      congrArg (actualHopfConnection (rotate (g z) z)) hD'
    _ = actualHopfRadianAngular (g z) (mfderiv IT IR g z v) + actualHopfConnection z v :=
      actualHopfConnection_joint_rotate (g z) z (mfderiv IT IR g z v) v
    _ = actualHopfRadianAngular (g z)
        (mfderiv IB IR f (actualHopfRound z) (mfderiv IT IB actualHopfRound z v)) +
        actualHopfConnection z v :=
      congrArg (fun u : ℝ => actualHopfRadianAngular (g z) u + actualHopfConnection z v) hComp
    _ = _ := add_comm _ _

/-- Cannas da Silva's sign: the group acts on connections by *inverse*
pullback. This is the literal inverse of the genuine gauge diffeomorphism
and the correction is the global π*(h*θ), not a globally lifted dθ. -/
theorem actualHopfGaugeAlpha_inverse_pullback (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (z : HopfS3) :
    actualHopfGaugePullbackAlpha (actualHopfGaugeDiffeomorph f hf).symm z =
      actualHopfConnection z - (actualHopfGaugeBaseAngular f (actualHopfRound z)).comp
        (mfderiv IT IB actualHopfRound z) := by
  let g : HopfS2 → RadianGroup := fun b => (f b)⁻¹
  have hg : ContMDiff IB IR ∞ g := actualHopfRadianGroup_inv_contMDiff.comp hf
  have he : ((actualHopfGaugeDiffeomorph f hf).symm : HopfS3 → HopfS3) =
      (actualHopfGaugeDiffeomorph g hg : HopfS3 → HopfS3) := rfl
  rw [he,actualHopfGaugeAlpha_forward g hg]
  apply ContinuousLinearMap.ext
  intro v
  change actualHopfConnection z v + actualHopfGaugeBaseAngular (fun b => (f b)⁻¹)
      (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) =
    actualHopfConnection z v -
      actualHopfGaugeBaseAngular f (actualHopfRound z) (mfderiv IT IB actualHopfRound z v)
  rw [actualHopfGaugeBaseAngular_inv f hf,sub_eq_add_neg]

#print axioms actualHopfRadianAngular_left_mul
#print axioms actualHopfRadianAngular_inv
#print axioms actualHopfRadianAngular_on_real_clock
#print axioms actualHopfGaugeBaseAngular_on_window
#print axioms actualHopfGaugeBaseAngular_exists_window
#print axioms actualHopfGaugeBaseAngular_inv
#print axioms actualHopfGaugeAlpha_forward
#print axioms actualHopfGaugeAlpha_inverse_pullback

end CannasHarness.Chapter25ActualHopfNativeGaugeConnection

import CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature

/-! Original §25.5 exercise (a) on the original round Hopf bundle.
The local base tensors of every actual smooth connection glue on
the literal overlap. The transition uses the real Hessian of the
actual stereographic change of coordinates, not a chosen angle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature
open Bundle Set Function Filter ComplexConjugate
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature
open CannasHarness.Chapter25ActualHopfNativeBasicDescent
open CannasHarness.Chapter25ActualHopfNativeAffineConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "C1" => ℂ →L[ℝ] ℝ

private def stereoExterior (K : ℂ → C1) (w u v : ℂ) : ℝ :=
  fderiv ℝ (fun x => K x v) w u - fderiv ℝ (fun x => K x u) w v

private theorem secondLEInfinity : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
  change (↑(2 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.2 le_top

/-- Naturality here is actual real differential calculus on the
transition germ: its second derivative terms cancel by symmetry. -/
private theorem stereoExterior_change (T : ℂ → ℂ) (C D : ℂ → C1)
    (w u v : ℂ) (hT : ContDiffAt ℝ ∞ T w)
    (hD : DifferentiableAt ℝ D (T w))
    (he : ∀ s : ℂ, (fun q => C q s) =ᶠ[𝓝 w] (fun q => D (T q) (fderiv ℝ T q s))) :
    stereoExterior C w u v =
      stereoExterior D (T w) (fderiv ℝ T w u) (fderiv ℝ T w v) := by
  let L := fderiv ℝ T w
  let H := fderiv ℝ (fderiv ℝ T) w
  let F := fderiv ℝ D (T w)
  have hLin : HasFDerivAt T L w := (hT.differentiableAt (by simp)).hasFDerivAt
  have hFD : HasFDerivAt (D ∘ T) (F.comp L) w := hD.hasFDerivAt.comp w hLin
  have h21 : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := secondLEInfinity
  have hH : HasFDerivAt (fderiv ℝ T) H w :=
    ((hT.fderiv_right (m := 1) h21).differentiableAt one_ne_zero).hasFDerivAt
  have hs : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using secondLEInfinity
  have hsym : IsSymmSndFDerivAt ℝ T w := hT.isSymmSndFDerivAt hs
  have hd (s t : ℂ) :
      fderiv ℝ (fun q => C q s) w t = D (T w) (H t s) + F (L t) (L s) := by
    let E : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ s
    have hE : HasFDerivAt (fun q => fderiv ℝ T q s) (E.comp H) w :=
      E.hasFDerivAt.comp w hH
    have hA := hFD.clm_apply hE
    have hh := (he s).fderiv_eq.trans hA.fderiv
    exact congrArg (fun e : ℂ →L[ℝ] ℝ => e t) hh
  have heD (s t : ℂ) : fderiv ℝ (fun q => D q s) (T w) t = F t s := by
    let E : C1 →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ s
    exact congrArg (fun e : ℂ →L[ℝ] ℝ => e t)
      (E.hasFDerivAt.comp (T w) hD.hasFDerivAt).fderiv
  have hh : H u v = H v u := hsym.eq u v
  unfold stereoExterior
  rw [hd v u, hd u v, heD (L v) (L u), heD (L u) (L v), hh]
  ring

private theorem capCoeff_clm_smooth (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) :
    ContDiff ℝ ∞ (actualHopfAnyCapCoeff A i) := by
  have he : actualHopfAnyCapCoeff A i = fun w =>
      actualHopfAnyCapCoeff A i w 1 • Complex.reCLM +
        actualHopfAnyCapCoeff A i w Complex.I • Complex.imCLM := by
    funext w
    apply ContinuousLinearMap.ext
    intro u
    let L := actualHopfAnyCapCoeff A i w
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
      calc
        _ = ((u.re : ℂ) + (u.im : ℂ) * Complex.I) := (Complex.re_add_im u).symm
        _ = _ := by
          change (↑u.re : ℂ) + ↑u.im * Complex.I = ↑u.re * 1 + ↑u.im * Complex.I
          rw [mul_one]
    have hL : L u = u.re * L 1 + u.im * L Complex.I :=
      (congrArg L hu).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])
    change L u = L 1 * u.re + L Complex.I * u.im
    rw [hL,mul_comm u.re,mul_comm u.im]
  rw [he]
  exact ((actualHopfAnyCapCoeff_contDiff A hA i 1).smul contDiff_const).add
    ((actualHopfAnyCapCoeff_contDiff A hA i Complex.I).smul contDiff_const)

private theorem alpha_smooth_connection :
    HopfActualNativeSmoothConnection actualHopfConnection :=
  ⟨actualHopfConnectionEvaluation_contMDiff,actualHopfConnection_generator_one,
    actualHopfConnection_fixed_phase_invariant⟩

private def relativeCapCoeff (A : ActualHopfConnectionCovector) (i : Fin 2) (w : ℂ) : C1 :=
  actualHopfAnyCapCoeff A i w - actualHopfAnyCapCoeff actualHopfConnection i w

private theorem relativeCapCoeff_smooth (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) :
    ContDiff ℝ ∞ (relativeCapCoeff A i) :=
  (capCoeff_clm_smooth A hA i).sub (capCoeff_clm_smooth actualHopfConnection alpha_smooth_connection i)

private theorem baseParam_smooth (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem baseRead_smoothAt (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) :
    ContMDiffAt IB IB ∞ (actualCapStereo i) b :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
    ((actualCapStereo_source i).symm ▸ hb)

private theorem capBase_left (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) :
    actualHopfBaseCapParam i (actualCapStereo i b) = b :=
  congrArg Subtype.val (actualCapStereo_inverse_left i ⟨b,hb⟩)

private theorem capBase_left_derivative (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i)
    (u : TangentSpace IB b) :
    (mfderiv IB IB (actualHopfBaseCapParam i) (actualCapStereo i b)
      (mfderiv IB IB (actualCapStereo i) b u) : ℂ) = u := by
  let B := actualHopfBaseCapParam i
  let S : HopfS2 → ℂ := actualCapStereo i
  have he : B ∘ S =ᶠ[𝓝 b] (id : HopfS2 → HopfS2) := by
    filter_upwards [(actualCaps_open i).mem_nhds hb] with x hx
    exact capBase_left i x hx
  have h₁ : MDifferentiableAt IB IB S b :=
    (baseRead_smoothAt i b hb).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt IB IB B (S b) :=
    (baseParam_smooth i).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := S) (g := B) b h₂ h₁ u
  have hm : mfderiv IB IB (B ∘ S) b = mfderiv IB IB id b := he.mfderiv_eq
  rw [hm,mfderiv_id] at h
  exact h.symm

/-- The transition in the actual original base charts, with statements
requiring precisely that the point lies in the target cap. -/
def actualHopfCurvatureCapTransition (i j : Fin 2) (w : ℂ) : ℂ :=
  actualCapStereo j (actualHopfBaseCapParam i w)

private theorem transition_smoothAt (i j : Fin 2) (w : ℂ)
    (hw : actualHopfBaseCapParam i w ∈ cap j) :
    ContDiffAt ℝ ∞ (actualHopfCurvatureCapTransition i j) w :=
  ((baseRead_smoothAt j (actualHopfBaseCapParam i w) hw).comp w
    (baseParam_smooth i).contMDiffAt).contDiffAt

private theorem transition_fderiv_read (i j : Fin 2) (w u : ℂ)
    (hw : actualHopfBaseCapParam i w ∈ cap j) :
    fderiv ℝ (actualHopfCurvatureCapTransition i j) w u =
      mfderiv IB IB (actualCapStereo j) (actualHopfBaseCapParam i w)
        (mfderiv IB IB (actualHopfBaseCapParam i) w u) := by
  let B := actualHopfBaseCapParam i
  let P : HopfS2 → ℂ := actualCapStereo j
  have h := mfderiv_comp_apply (f := B) (g := P) w
    ((baseRead_smoothAt j (B w) hw).mdifferentiableAt (by simp))
    ((baseParam_smooth i).mdifferentiableAt (by simp)) u
  rw [mfderiv_eq_fderiv] at h
  exact h

private theorem relativeCapCoeff_via_base (A : ActualHopfConnectionCovector)
    (η : ActualHopfBaseCovector)
    (he : actualHopfPullbackBaseCovector η = (fun z => A z - actualHopfConnection z))
    (i : Fin 2) (w u : ℂ) :
    relativeCapCoeff A i w u =
      η (actualHopfBaseCapParam i w) (mfderiv IB IB (actualHopfBaseCapParam i) w u) := by
  let S := actualHopfSectionInStereo i
  let B := actualHopfBaseCapParam i
  let v : TangentSpace IT (S w) := mfderiv IB IT S w u
  have ep : actualHopfRound ∘ S = B :=
    funext (fun y => actualCapSection_projection i (actualCapStereoInverse i y))
  have hS : ContMDiff IB IT ∞ S :=
    (actualCapSection_contMDiff i).comp (actualCapStereoInverse_contMDiff i)
  have h := mfderiv_comp_apply (f := S) (g := actualHopfRound) w
    (actualHopfRound_contMDiff.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)) u
  rw [ep] at h
  let U : ℂ := mfderiv IB IB B w u
  have hU : (mfderiv IT IB actualHopfRound (S w) v : ℂ) = U := h.symm
  have ht := DFunLike.congr_fun (congrFun he (S w)) v
  change η (actualHopfRound (S w)) (mfderiv IT IB actualHopfRound (S w) v) =
    relativeCapCoeff A i w u at ht
  exact ht.symm.trans ((congrArg (fun x : ℂ => η (actualHopfRound (S w)) x) hU).trans
    (congrArg (fun b : HopfS2 => η b U) (congrFun ep w)))

private theorem relativeCapCoeff_transition (A : ActualHopfConnectionCovector)
    (η : ActualHopfBaseCovector)
    (he : actualHopfPullbackBaseCovector η = (fun z => A z - actualHopfConnection z))
    (i j : Fin 2) (w u : ℂ) (h : actualHopfBaseCapParam i w ∈ cap j) :
    relativeCapCoeff A i w u =
      relativeCapCoeff A j (actualHopfCurvatureCapTransition i j w)
        (fderiv ℝ (actualHopfCurvatureCapTransition i j) w u) := by
  let B := actualHopfBaseCapParam i
  let E := actualHopfBaseCapParam j
  let T := actualHopfCurvatureCapTransition i j
  let U : ℂ := mfderiv IB IB B w u
  let V : ℂ := fderiv ℝ T w u
  have hV : V = mfderiv IB IB (actualCapStereo j) (B w) U := transition_fderiv_read i j w u h
  have e₁ : E (T w) = B w := capBase_left j (B w) h
  have hU : (mfderiv IB IB E (T w) V : ℂ) = U :=
    (congrArg (fun v : ℂ => (mfderiv IB IB E (T w) v : ℂ)) hV).trans
      (capBase_left_derivative j (B w) h U)
  have e₂ := relativeCapCoeff_via_base A η he i w u
  have e₃ := relativeCapCoeff_via_base A η he j (T w) V
  exact e₂.trans ((congrArg (fun b : HopfS2 => η b U) e₁.symm).trans
    ((congrArg (fun v : ℂ => η (E (T w)) v) hU.symm).trans e₃.symm))

private theorem relativeCapExterior_covariant (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i j : Fin 2) (w u v : ℂ)
    (hw : actualHopfBaseCapParam i w ∈ cap j) :
    stereoExterior (relativeCapCoeff A i) w u v =
      stereoExterior (relativeCapCoeff A j) (actualHopfCurvatureCapTransition i j w)
        (fderiv ℝ (actualHopfCurvatureCapTransition i j) w u)
        (fderiv ℝ (actualHopfCurvatureCapTransition i j) w v) := by
  let B := actualHopfBaseCapParam i
  let T := actualHopfCurvatureCapTransition i j
  obtain ⟨hH,hI⟩ := actualHopfConnection_difference_basic A actualHopfConnection
    hA.2.1 actualHopfConnection_generator_one hA.2.2 actualHopfConnection_fixed_phase_invariant
  let η := actualHopfDescendedCovector (fun z => A z - actualHopfConnection z)
  have he := actualHopfDescendedCovector_pullback (fun z => A z - actualHopfConnection z) hH hI
  have hOpen : IsOpen (B ⁻¹' cap j) := (actualCaps_open j).preimage (baseParam_smooth i).continuous
  have hNear (s : ℂ) : (fun q => relativeCapCoeff A i q s) =ᶠ[𝓝 w]
      (fun q => relativeCapCoeff A j (T q) (fderiv ℝ T q s)) := by
    filter_upwards [hOpen.mem_nhds (show w ∈ B ⁻¹' cap j from hw)] with q hq
    exact relativeCapCoeff_transition A η he i j q s hq
  exact stereoExterior_change T (relativeCapCoeff A i) (relativeCapCoeff A j) w u v
    (transition_smoothAt i j w hw) ((relativeCapCoeff_smooth A hA j).differentiable (by simp) (T w)) hNear

private theorem relativeCapExterior_sub (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (w u v : ℂ) :
    stereoExterior (relativeCapCoeff A i) w u v =
      actualHopfAnyCapExterior A i w u v - actualHopfAnyCapExterior actualHopfConnection i w u v := by
  have hD (s t : ℂ) :
      fderiv ℝ (fun q => relativeCapCoeff A i q s) w t =
        fderiv ℝ (fun q => actualHopfAnyCapCoeff A i q s) w t -
          fderiv ℝ (fun q => actualHopfAnyCapCoeff actualHopfConnection i q s) w t := by
    change (fderiv ℝ (fun q => actualHopfAnyCapCoeff A i q s -
      actualHopfAnyCapCoeff actualHopfConnection i q s) w) t = _
    rw [fderiv_fun_sub ((actualHopfAnyCapCoeff_contDiff A hA i s).differentiable (by simp) w)
      ((actualHopfAnyCapCoeff_contDiff actualHopfConnection alpha_smooth_connection i s).differentiable
        (by simp) w)]
    rfl
  unfold stereoExterior actualHopfAnyCapExterior
  rw [hD v u,hD u v]
  ring

private theorem alphaCapEqStereo (i : Fin 2) (w u : ℂ) :
    actualHopfAnyCapCoeff actualHopfConnection i w u = actualHopfStereoPotential w u := by
  rw [actualHopfAnyCapCoeff_eq_clock_zero actualHopfConnection i 0 w u]
  have he : actualHopfGaugeClockPoint i 0 = actualHopfCapParam i := by
    funext p
    change ((actualHopfCapClockChart i 0).symm p).val = actualHopfCapParam i p
    rw [actualHopfCapClockChart_inverse]
    rfl
  unfold actualHopfAnyClockCoeff
  rw [he,actualHopfConnection_capParam,actualHopfStereoPotential_apply,add_zero]
  rfl

private theorem alphaCapExterior_is_stereo (i : Fin 2) (w u v : ℂ) :
    actualHopfAnyCapExterior actualHopfConnection i w u v = actualHopfStereoCurvature w u v := by
  unfold actualHopfAnyCapExterior
  rw [funext (fun q => alphaCapEqStereo i q v),funext (fun q => alphaCapEqStereo i q u)]
  exact (actualHopfStereoCurvature_is_exterior w u v).symm

private theorem localCurvature_add_reference (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (b : hopfCapOpen i)
    (u v : TangentSpace IB b.val) :
    actualHopfAnyLocalBaseCurvature A i b u v =
      actualHopfBaseCurvature b.val u v +
        stereoExterior (relativeCapCoeff A i) (actualCapStereo i b.val)
          (mfderiv IB IB (actualCapStereo i) b.val u)
          (mfderiv IB IB (actualCapStereo i) b.val v) := by
  let w := actualCapStereo i b.val
  let U : ℂ := mfderiv IB IB (actualCapStereo i) b.val u
  let V : ℂ := mfderiv IB IB (actualCapStereo i) b.val v
  change actualHopfAnyCapExteriorTensor A i w U V =
    actualHopfBaseCurvature b.val u v + stereoExterior (relativeCapCoeff A i) w U V
  rw [actualHopfAnyCapExteriorTensor_apply A hA,relativeCapExterior_sub A hA,
    alphaCapExterior_is_stereo,actualHopfBaseCurvature_in_cap i b.val b.property]
  have hβ := actualHopfBaseCapTensor_apply i b.val u v
  change actualHopfBaseCapTensor i b.val u v = actualHopfStereoCurvature w U V at hβ
  linarith only [hβ]

/-- The literal cap tensors agree at the same actual tangent vectors
of the same round base point on the genuine open overlap. -/
theorem actualHopfAnyLocalBaseCurvature_overlap (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i j : Fin 2) (b : HopfS2)
    (hi : b ∈ cap i) (hj : b ∈ cap j) (u v : TangentSpace IB b) :
    actualHopfAnyLocalBaseCurvature A i ⟨b,hi⟩ u v =
      actualHopfAnyLocalBaseCurvature A j ⟨b,hj⟩ u v := by
  let w := actualCapStereo i b
  let B := actualHopfBaseCapParam i
  let T := actualHopfCurvatureCapTransition i j
  let U : ℂ := mfderiv IB IB (actualCapStereo i) b u
  let V : ℂ := mfderiv IB IB (actualCapStereo i) b v
  let U' : ℂ := mfderiv IB IB (actualCapStereo j) b u
  let V' : ℂ := mfderiv IB IB (actualCapStereo j) b v
  have hb : B w = b := capBase_left i b hi
  have hOver : B w ∈ cap j := hb.symm ▸ hj
  have hw : T w = actualCapStereo j b := congrArg (fun x : HopfS2 => actualCapStereo j x) hb
  have hU : fderiv ℝ T w U = U' :=
    (transition_fderiv_read i j w U hOver).trans
      ((congrArg (fun x : ℂ => (mfderiv IB IB (actualCapStereo j) (B w) x : ℂ))
        (capBase_left_derivative i b hi u)).trans
        (congrArg (fun x : HopfS2 => (mfderiv IB IB (actualCapStereo j) x u : ℂ)) hb))
  have hV : fderiv ℝ T w V = V' :=
    (transition_fderiv_read i j w V hOver).trans
      ((congrArg (fun x : ℂ => (mfderiv IB IB (actualCapStereo j) (B w) x : ℂ))
        (capBase_left_derivative i b hi v)).trans
        (congrArg (fun x : HopfS2 => (mfderiv IB IB (actualCapStereo j) x v : ℂ)) hb))
  have hCov := relativeCapExterior_covariant A hA i j w U V hOver
  change stereoExterior (relativeCapCoeff A i) w U V =
    stereoExterior (relativeCapCoeff A j) (T w) (fderiv ℝ T w U) (fderiv ℝ T w V) at hCov
  have hEq := hCov.trans ((congrArg (fun x : ℂ =>
    stereoExterior (relativeCapCoeff A j) x (fderiv ℝ T w U) (fderiv ℝ T w V)) hw).trans
    (congrArg₂ (stereoExterior (relativeCapCoeff A j) (actualCapStereo j b)) hU hV))
  rw [localCurvature_add_reference A hA i ⟨b,hi⟩ u v,
    localCurvature_add_reference A hA j ⟨b,hj⟩ u v]
  exact congrArg (fun t : ℝ => actualHopfBaseCurvature b u v + t) hEq

abbrev ActualHopfBaseTwoCovector :=
  (b : HopfS2) → TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ

/-- One globally defined tensor on the original base, without
choosing a smooth cap selector. Smoothness is chartwise below. -/
def actualHopfAnyGlobalBaseCurvature (A : ActualHopfConnectionCovector) : ActualHopfBaseTwoCovector := by
  classical
  intro b
  exact if h : b ∈ cap 0 then actualHopfAnyLocalBaseCurvature A 0 ⟨b,h⟩
    else actualHopfAnyLocalBaseCurvature A 1 ⟨b,(actualCaps_cover b).resolve_left h⟩

theorem actualHopfAnyGlobalBaseCurvature_in_cap (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (b : HopfS2) (hi : b ∈ cap i)
    (u v : TangentSpace IB b) :
    actualHopfAnyGlobalBaseCurvature A b u v = actualHopfAnyLocalBaseCurvature A i ⟨b,hi⟩ u v := by
  classical
  unfold actualHopfAnyGlobalBaseCurvature
  by_cases h : b ∈ cap 0
  · rw [dif_pos h]
    exact actualHopfAnyLocalBaseCurvature_overlap A hA 0 i b h hi u v
  · rw [dif_neg h]
    exact actualHopfAnyLocalBaseCurvature_overlap A hA 1 i b ((actualCaps_cover b).resolve_left h) hi u v

theorem actualHopfAnyGlobalBaseCurvature_native_smooth (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) =>
      actualHopfAnyGlobalBaseCurvature A (actualHopfBaseCapParam i p.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.2)) := by
  have he : (fun p : ℂ × (ℂ × ℂ) =>
      actualHopfAnyGlobalBaseCurvature A (actualHopfBaseCapParam i p.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.2)) =
      (fun p => actualHopfAnyCapExteriorTensor A i p.1 p.2.1 p.2.2) := by
    funext p
    exact (actualHopfAnyGlobalBaseCurvature_in_cap A hA i (actualHopfBaseCapParam i p.1)
      (actualCapStereoInverse i p.1).property _ _).trans
        (actualHopfAnyLocalBaseCurvature_stereo A i p.1 p.2.1 p.2.2)
  rw [he]
  exact actualHopfAnyCapExteriorTensor_eval_smooth A hA i

theorem actualHopfAnyGlobalBaseCurvature_alternating (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (b : HopfS2) (u : TangentSpace IB b) :
    actualHopfAnyGlobalBaseCurvature A b u u = 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  rw [actualHopfAnyGlobalBaseCurvature_in_cap A hA i b hi u u]
  let U : ℂ := mfderiv IB IB (actualCapStereo i) b u
  change actualHopfAnyCapExteriorTensor A i (actualCapStereo i b) U U = 0
  rw [actualHopfAnyCapExteriorTensor_apply A hA]
  exact sub_self _

theorem actualHopfAnyClockExterior_eq_global_base_pullback (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfAnyClockExterior A i a p u v =
      actualHopfAnyGlobalBaseCurvature A (actualHopfRound (actualHopfGaugeClockPoint i a p))
        (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
          (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p u))
        (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
          (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p v)) := by
  let Z := actualHopfGaugeClockPoint i a
  let b := actualHopfBaseCapParam i p.1
  have hb : actualHopfRound (Z p) = b := by
    change actualHopfRound ((actualHopfCapClockChart i a).symm p).val = b
    rw [actualHopfCapClockChart_inverse]
    exact actualHopfCapParam_projects i p
  let U : ℂ := mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p u)
  let V : ℂ := mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p v)
  have h := actualHopfAnyClockExterior_eq_local_base_pullback A hA i a p u v
  exact h.trans ((actualHopfAnyGlobalBaseCurvature_in_cap A hA i b
    (actualCapStereoInverse i p.1).property U V).symm.trans
      (congrArg (fun b' : HopfS2 => actualHopfAnyGlobalBaseCurvature A b' U V) hb.symm))

theorem actualHopfAnyGlobalBaseCurvature_unique (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) :
    ∃! K : ActualHopfBaseTwoCovector, ∀ (i : Fin 2) (b : HopfS2) (hi : b ∈ cap i)
      (u v : TangentSpace IB b), K b u v = actualHopfAnyLocalBaseCurvature A i ⟨b,hi⟩ u v := by
  refine ⟨actualHopfAnyGlobalBaseCurvature A,actualHopfAnyGlobalBaseCurvature_in_cap A hA,?_⟩
  intro K hK
  funext b
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  exact (hK i b hi u v).trans (actualHopfAnyGlobalBaseCurvature_in_cap A hA i b hi u v).symm

#print axioms actualHopfAnyLocalBaseCurvature_overlap
#print axioms actualHopfAnyGlobalBaseCurvature_in_cap
#print axioms actualHopfAnyGlobalBaseCurvature_native_smooth
#print axioms actualHopfAnyGlobalBaseCurvature_alternating
#print axioms actualHopfAnyClockExterior_eq_global_base_pullback
#print axioms actualHopfAnyGlobalBaseCurvature_unique
end CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature

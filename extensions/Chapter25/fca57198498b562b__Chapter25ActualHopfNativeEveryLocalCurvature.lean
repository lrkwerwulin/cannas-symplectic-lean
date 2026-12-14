import CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
import CannasHarness.Chapter25ActualHopfNativeBasicDescent

/-! Original §25.5 exercise (a), for every smooth connection on the
original Hopf bundle: on each literal cap its real-clock exterior
is the pullback of the native exterior of the original section form.
This establishes the true local horizontal/basic expression, not
cross-cap descent or infinite-dimensional moment-map geometry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature
open Bundle Set Function ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeBasicDescent
open CannasHarness.Chapter25ActualHopfNativeAffineConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "TB" => TangentBundle IT HopfS3

/-- The actual fixed cap section of the original principal bundle. -/
def actualHopfSectionInStereo (i : Fin 2) (w : ℂ) : HopfS3 :=
  actualCapSection i (actualCapStereoInverse i w)

def actualHopfAnyCapCoeff (A : ActualHopfConnectionCovector) (i : Fin 2) (w : ℂ) :
    ℂ →L[ℝ] ℝ :=
  (A (actualHopfSectionInStereo i w)).comp (mfderiv IB IT (actualHopfSectionInStereo i) w)

private theorem clockPoint_eq_capParam (i : Fin 2) (a : ℝ) :
    actualHopfGaugeClockPoint i a = actualHopfCapParam i := by
  funext p
  change ((actualHopfCapClockChart i a).symm p).val = actualHopfCapParam i p
  rw [actualHopfCapClockChart_inverse]
  rfl

private theorem clockPoint_zero (i : Fin 2) (a : ℝ) :
    actualHopfGaugeClockPoint i a ∘ (fun w : ℂ => (w,(0 : ℝ))) = actualHopfSectionInStereo i := by
  funext w
  change actualHopfGaugeClockPoint i a (w,0) = _
  rw [clockPoint_eq_capParam,actualHopfCapParam,actualHopfRadianOrbit_zero]
  rfl

private theorem clockAtZero_derivative (i : Fin 2) (a : ℝ) (w u : ℂ) :
    (mfderiv IBR IT (actualHopfGaugeClockPoint i a) (w,0) (u,0) : X3) =
      mfderiv IB IT (actualHopfSectionInStereo i) w u := by
  let j : ℂ → ℂ × ℝ := fun w => (w,0)
  let Z := actualHopfGaugeClockPoint i a
  have hZ : ContMDiff IBR IT ∞ Z := by
    change ContMDiff IBR IT ∞ (actualHopfGaugeClockPoint i a)
    rw [clockPoint_eq_capParam]
    exact actualHopfCapParam_contMDiff i
  have hJ : MDifferentiableAt IB IBR j w :=
    (mdifferentiableAt_id (I := IB) (x := w)).prodMk
      (mdifferentiableAt_const (I := IB) (I' := IR) (c := (0 : ℝ)))
  have hj : (mfderiv IB IBR j w u : ℂ × ℝ) = (u,0) := by
    change (mfderiv IB IBR (fun y : ℂ => ((id : ℂ → ℂ) y,(0 : ℝ))) w u : ℂ × ℝ) = _
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const]
    rfl
  have h := mfderiv_comp_apply (f := j) (g := Z) w (hZ.mdifferentiableAt (by simp)) hJ u
  have he : Z ∘ j = actualHopfSectionInStereo i := clockPoint_zero i a
  rw [he,hj] at h
  exact h.symm

theorem actualHopfAnyCapCoeff_eq_clock_zero (A : ActualHopfConnectionCovector)
    (i : Fin 2) (a : ℝ) (w u : ℂ) :
    actualHopfAnyCapCoeff A i w u = actualHopfAnyClockCoeff A i a (w,0) (u,0) := by
  let Z := actualHopfGaugeClockPoint i a
  let S := actualHopfSectionInStereo i
  have hp : Z (w,0) = S w := congrFun (clockPoint_zero i a) w
  let v : X3 := mfderiv IB IT S w u
  have hv : (mfderiv IBR IT Z (w,0) (u,0) : X3) = v := clockAtZero_derivative i a w u
  change A (S w) v = A (Z (w,0)) (mfderiv IBR IT Z (w,0) (u,0))
  exact ((congrArg (fun x : X3 => A (Z (w,0)) x) hv).trans
    (congrArg (fun z : HopfS3 => A z v) hp)).symm

theorem actualHopfAnyCapCoeff_contDiff (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (u : ℂ) :
    ContDiff ℝ ∞ (fun w => actualHopfAnyCapCoeff A i w u) := by
  have hc := actualHopfAnyClockCoeff_contDiff A hA.1 i 0 (u,0)
  have hJ : ContDiff ℝ ∞ (fun w : ℂ => (w,(0 : ℝ))) := contDiff_id.prodMk contDiff_const
  have he : (fun w => actualHopfAnyCapCoeff A i w u) =
      (fun p => actualHopfAnyClockCoeff A i 0 p (u,0)) ∘ (fun w : ℂ => (w,(0 : ℝ))) :=
    funext (fun w => actualHopfAnyCapCoeff_eq_clock_zero A i 0 w u)
  rw [he]
  exact hc.comp hJ

private theorem baseParam_contMDiff (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem clock_projects (i : Fin 2) (a : ℝ) :
    actualHopfRound ∘ actualHopfGaugeClockPoint i a =
      actualHopfBaseCapParam i ∘ (Prod.fst : ℂ × ℝ → ℂ) := by
  rw [clockPoint_eq_capParam]
  exact funext (actualHopfCapParam_projects i)

private theorem clock_projected_derivative (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
      (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s) : ℂ) =
    mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1 := by
  let Z := actualHopfGaugeClockPoint i a
  let B := actualHopfBaseCapParam i
  have hZ : ContMDiff IBR IT ∞ Z := by
    change ContMDiff IBR IT ∞ (actualHopfGaugeClockPoint i a)
    rw [clockPoint_eq_capParam]
    exact actualHopfCapParam_contMDiff i
  have h₁ := mfderiv_comp_apply (f := Z) (g := actualHopfRound) p
    (actualHopfRound_contMDiff.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) s
  have hF : MDifferentiableAt IBR IB (Prod.fst : ℂ × ℝ → ℂ) p := mdifferentiableAt_fst
  have h₂ := mfderiv_comp_apply (f := (Prod.fst : ℂ × ℝ → ℂ)) (g := B) p
    ((baseParam_contMDiff i).mdifferentiableAt (by simp)) hF s
  rw [mfderiv_fst] at h₂
  change mfderiv IBR IB (B ∘ Prod.fst) p s = mfderiv IB IB B p.1 s.1 at h₂
  have he : actualHopfRound ∘ Z = B ∘ Prod.fst := clock_projects i a
  rw [he] at h₁
  exact h₁.symm.trans h₂

private theorem basicClockEval (η : ActualHopfBaseCovector) (i : Fin 2) (a : ℝ)
    (p s : ℂ × ℝ) :
    actualHopfAnyClockCoeff (actualHopfPullbackBaseCovector η) i a p s =
      η (actualHopfBaseCapParam i p.1) (mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1) := by
  let Z := actualHopfGaugeClockPoint i a
  let u : ℂ := mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1
  have hp : actualHopfRound (Z p) = actualHopfBaseCapParam i p.1 :=
    congrFun (clock_projects i a) p
  change η (actualHopfRound (Z p))
    (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s)) = _
  exact (congrArg (fun v : ℂ => η (actualHopfRound (Z p)) v)
    (clock_projected_derivative i a p s)).trans (congrArg (fun b : HopfS2 => η b u) hp)

private theorem alphaClockEval (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    actualHopfAnyClockCoeff actualHopfConnection i a p s =
      -(conj p.1*s.1).im / bookRoundSphereDenominator p.1 + s.2 := by
  unfold actualHopfAnyClockCoeff
  rw [clockPoint_eq_capParam]
  exact actualHopfConnection_capParam i p.1 s.1 p.2 s.2

/-- In the original clock the horizontal coefficients are the pulled
section form, and the coefficient of the original radian time is one. -/
theorem actualHopfAnyClockCoeff_eq_section_add_clock (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    actualHopfAnyClockCoeff A i a p s = actualHopfAnyCapCoeff A i p.1 s.1 + s.2 := by
  let D : ActualHopfConnectionCovector := fun z => A z - actualHopfConnection z
  obtain ⟨hH,hI⟩ := actualHopfConnection_difference_basic A actualHopfConnection
    hA.2.1 actualHopfConnection_generator_one hA.2.2 actualHopfConnection_fixed_phase_invariant
  let η := actualHopfDescendedCovector D
  have hpull : actualHopfPullbackBaseCovector η = D :=
    actualHopfDescendedCovector_pullback D hH hI
  have hη (q t : ℂ × ℝ) :
      actualHopfAnyClockCoeff A i a q t - actualHopfAnyClockCoeff actualHopfConnection i a q t =
      η (actualHopfBaseCapParam i q.1) (mfderiv IB IB (actualHopfBaseCapParam i) q.1 t.1) := by
    rw [← basicClockEval η i a q t,hpull]
    rfl
  have he := actualHopfAnyCapCoeff_eq_clock_zero A i a p.1 s.1
  have h₁ := hη p s
  have h₂ := hη (p.1,0) (s.1,0)
  have h₃ := alphaClockEval i a p s
  have h₄ := alphaClockEval i a (p.1,0) (s.1,0)
  change actualHopfAnyClockCoeff A i a (p.1,0) (s.1,0) -
      actualHopfAnyClockCoeff actualHopfConnection i a (p.1,0) (s.1,0) =
      η (actualHopfBaseCapParam i p.1) (mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1) at h₂
  change actualHopfAnyClockCoeff actualHopfConnection i a (p.1,0) (s.1,0) =
      -(conj p.1*s.1).im / bookRoundSphereDenominator p.1 + (0 : ℝ) at h₄
  linarith only [he,h₁,h₂,h₃,h₄]

/-- The actual exterior of the cap section form in its base chart. -/
def actualHopfAnyCapExterior (A : ActualHopfConnectionCovector)
    (i : Fin 2) (w u v : ℂ) : ℝ :=
  fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y v) w u -
    fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y u) w v

theorem actualHopfAnyClockExterior_eq_section_exterior (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfAnyClockExterior A i a p u v = actualHopfAnyCapExterior A i p.1 u.1 v.1 := by
  have hD (s t : ℂ × ℝ) :
      fderiv ℝ (fun q => actualHopfAnyClockCoeff A i a q s) p t =
        fderiv ℝ (fun w => actualHopfAnyCapCoeff A i w s.1) p.1 t.1 := by
    rw [funext (fun q => actualHopfAnyClockCoeff_eq_section_add_clock A hA i a q s)]
    have h := (actualHopfAnyCapCoeff_contDiff A hA i s.1).differentiable (by simp) p.1
    exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L t)
      ((h.hasFDerivAt.comp p hasFDerivAt_fst).add_const s.2).fderiv
  unfold actualHopfAnyClockExterior actualHopfAnyCapExterior
  rw [hD v u,hD u v]

private theorem complex_covector_coordinates (L : ℂ →L[ℝ] ℝ) (u : ℂ) :
    L u = u.re * L 1 + u.im * L Complex.I := by
  have he : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    calc
      _ = ((u.re : ℂ) + (u.im : ℂ) * Complex.I) := (Complex.re_add_im u).symm
      _ = _ := by
        change (↑u.re : ℂ) + ↑u.im * Complex.I = ↑u.re * 1 + ↑u.im * Complex.I
        rw [mul_one]
  exact (congrArg L he).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

private theorem capCoeff_derivative (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (w u v : ℂ) :
    fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y v) w u =
      v.re * fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y 1) w u +
      v.im * fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y Complex.I) w u := by
  let F := fun y => actualHopfAnyCapCoeff A i y 1
  let G := fun y => actualHopfAnyCapCoeff A i y Complex.I
  have f := ((actualHopfAnyCapCoeff_contDiff A hA i 1).differentiable (by simp) w).hasFDerivAt
  have g := ((actualHopfAnyCapCoeff_contDiff A hA i Complex.I).differentiable (by simp) w).hasFDerivAt
  have h := (f.const_mul v.re).add (g.const_mul v.im)
  have he : (fun y => actualHopfAnyCapCoeff A i y v) = fun y => v.re * F y + v.im * G y :=
    funext (fun y => complex_covector_coordinates (actualHopfAnyCapCoeff A i y) v)
  rw [he]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h.fderiv

def actualHopfAnyCapExteriorTensor (A : ActualHopfConnectionCovector)
    (i : Fin 2) (w : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  let L := fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y 1) w
  let M := fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y Complex.I) w
  L.smulRight Complex.reCLM + M.smulRight Complex.imCLM -
    (Complex.reCLM.smulRight L + Complex.imCLM.smulRight M)

theorem actualHopfAnyCapExteriorTensor_apply (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (w u v : ℂ) :
    actualHopfAnyCapExteriorTensor A i w u v = actualHopfAnyCapExterior A i w u v := by
  unfold actualHopfAnyCapExterior
  rw [capCoeff_derivative A hA i w u v,capCoeff_derivative A hA i w v u]
  simp [actualHopfAnyCapExteriorTensor, mul_comm]

theorem actualHopfAnyCapExteriorTensor_eval_smooth (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) :
    ContDiff ℝ ∞ (fun q : ℂ × (ℂ × ℂ) => actualHopfAnyCapExteriorTensor A i q.1 q.2.1 q.2.2) := by
  let F : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y 1)
  let G : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y Complex.I)
  let P := ℂ × (ℂ × ℂ)
  have hF : ContDiff ℝ ∞ F := (actualHopfAnyCapCoeff_contDiff A hA i 1).fderiv_right (by simp)
  have hG : ContDiff ℝ ∞ G := (actualHopfAnyCapCoeff_contDiff A hA i Complex.I).fderiv_right (by simp)
  have hU : ContDiff ℝ ∞ (fun q : P => q.2.1) := contDiff_fst.comp contDiff_snd
  have hV : ContDiff ℝ ∞ (fun q : P => q.2.2) := contDiff_snd.comp contDiff_snd
  have hFU : ContDiff ℝ ∞ (fun q : P => F q.1 q.2.1) :=
    (hF.comp contDiff_fst).clm_apply hU
  have hFV : ContDiff ℝ ∞ (fun q : P => F q.1 q.2.2) :=
    (hF.comp contDiff_fst).clm_apply hV
  have hGU : ContDiff ℝ ∞ (fun q : P => G q.1 q.2.1) :=
    (hG.comp contDiff_fst).clm_apply hU
  have hGV : ContDiff ℝ ∞ (fun q : P => G q.1 q.2.2) :=
    (hG.comp contDiff_fst).clm_apply hV
  change ContDiff ℝ ∞ (fun q : P => F q.1 q.2.1 * q.2.2.re + G q.1 q.2.1 * q.2.2.im -
    (q.2.1.re * F q.1 q.2.2 + q.2.1.im * G q.1 q.2.2))
  exact ((hFU.mul (Complex.reCLM.contDiff.comp hV)).add
    (hGU.mul (Complex.imCLM.contDiff.comp hV))).sub
      (((Complex.reCLM.contDiff.comp hU).mul hFV).add
        ((Complex.imCLM.contDiff.comp hU).mul hGV))

private theorem capRead_derivative (i : Fin 2) (w u : ℂ) :
    (mfderiv IB IB (actualCapStereo i) (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u) : ℂ) = u := by
  have hSource : actualHopfBaseCapParam i w ∈ (actualCapStereo i).source := by
    rw [actualCapStereo_source]
    exact (actualCapStereoInverse i w).property
  have hc : ContMDiffAt IB IB ∞ (actualCapStereo i) (actualHopfBaseCapParam i w) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i)) hSource
  have h := mfderiv_comp_apply w (hc.mdifferentiableAt (by simp))
    ((baseParam_contMDiff i).mdifferentiableAt (by simp)) u
  have he : (actualCapStereo i : HopfS2 → ℂ) ∘ actualHopfBaseCapParam i = id :=
    funext (actualCapStereo_inverse_right i)
  rw [he,mfderiv_id] at h
  exact h.symm

/-- The actual local native base tensor on the given original cap,
not a different total space or a chart-synthetic substitute. -/
def actualHopfAnyLocalBaseCurvature (A : ActualHopfConnectionCovector)
    (i : Fin 2) (b : hopfCapOpen i) :
    TangentSpace IB b.val →L[ℝ] TangentSpace IB b.val →L[ℝ] ℝ :=
  let J := mfderiv IB IB (actualCapStereo i) b.val
  let w := actualCapStereo i b.val
  let L := (fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y 1) w).comp J
  let M := (fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y Complex.I) w).comp J
  let x := Complex.reCLM.comp J
  let y := Complex.imCLM.comp J
  L.smulRight x + M.smulRight y - (x.smulRight L + y.smulRight M)

theorem actualHopfAnyLocalBaseCurvature_stereo (A : ActualHopfConnectionCovector)
    (i : Fin 2) (w u v : ℂ) :
    actualHopfAnyLocalBaseCurvature A i (actualCapStereoInverse i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) =
    actualHopfAnyCapExteriorTensor A i w u v := by
  let B := actualHopfBaseCapParam i
  let L := fun q : ℂ => fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y 1) q
  let M := fun q : ℂ => fderiv ℝ (fun y => actualHopfAnyCapCoeff A i y Complex.I) q
  let K := fun w u v : ℂ => L w u * v.re + M w u * v.im - (u.re * L w v + u.im * M w v)
  let J := mfderiv IB IB (actualCapStereo i) (B w)
  change K (actualCapStereo i (B w)) (J (mfderiv IB IB B w u))
    (J (mfderiv IB IB B w v)) = K w u v
  have hW : actualCapStereo i (B w) = w := actualCapStereo_inverse_right i w
  have hU : (J (mfderiv IB IB B w u) : ℂ) = u := capRead_derivative i w u
  have hV : (J (mfderiv IB IB B w v) : ℂ) = v := capRead_derivative i w v
  let U : ℂ := J (mfderiv IB IB B w u)
  let V : ℂ := J (mfderiv IB IB B w v)
  change K (actualCapStereo i (B w)) U V = K w u v
  exact (congrArg (fun x : ℂ => K x U V) hW).trans (congrArg₂ (K w) hU hV)

theorem actualHopfAnyClockExterior_eq_local_base_pullback (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfAnyClockExterior A i a p u v =
      actualHopfAnyLocalBaseCurvature A i (actualCapStereoInverse i p.1)
        (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
          (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p u))
        (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
          (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p v)) := by
  rw [actualHopfAnyClockExterior_eq_section_exterior A hA i a p u v,
    clock_projected_derivative,clock_projected_derivative,actualHopfAnyLocalBaseCurvature_stereo,
    actualHopfAnyCapExteriorTensor_apply A hA]

#print axioms actualHopfAnyCapCoeff_eq_clock_zero
#print axioms actualHopfAnyClockCoeff_eq_section_add_clock
#print axioms actualHopfAnyClockExterior_eq_section_exterior
#print axioms actualHopfAnyCapExteriorTensor_eval_smooth
#print axioms actualHopfAnyLocalBaseCurvature_stereo
#print axioms actualHopfAnyClockExterior_eq_local_base_pullback
end CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature

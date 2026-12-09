import CannasHarness.CodexAIGCChapter30NativeCartanSphereBoundaryCoefficient

/-! Genuine joint continuity of the chart coefficients and of their
ordinary outward integral on the compact unit sphere. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4500000

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanBoundary

variable {m : ℕ}

def SphereChartContinuous {k : ℕ} (B : ℝ → Form (SphereModel m) (Sphere m) k) : Prop :=
  ∀ p : Sphere m, Continuous (fun z : ℝ × SphereModel m => Form.inChart (B z.1) p z.2)

theorem sphereChartContinuous_const {k : ℕ} {A : Form (SphereModel m) (Sphere m) k}
    (hA : A.IsSmooth) : SphereChartContinuous (fun _ => A) := by
  intro p
  have h := (hA p).continuousOn
  rw [nativeSphereChart_target p,continuousOn_univ] at h
  exact h.comp continuous_snd

theorem sphereChartContinuous_add {k : ℕ} {A B : ℝ → Form (SphereModel m) (Sphere m) k}
    (hA : SphereChartContinuous A) (hB : SphereChartContinuous B) :
    SphereChartContinuous (fun r => A r+B r) := by
  intro p
  have h := (hA p).add (hB p)
  apply h.congr
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem sphereChartContinuous_smul {k : ℕ} {A : ℝ → Form (SphereModel m) (Sphere m) k}
    (hA : SphereChartContinuous A) {c : ℝ → ℝ} (hc : Continuous c) :
    SphereChartContinuous (fun r => c r • A r) := by
  intro p
  have h := (hc.comp continuous_fst).smul (hA p)
  apply h.congr
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem sphereChartContinuous_neg {k : ℕ} {A : ℝ → Form (SphereModel m) (Sphere m) k}
    (hA : SphereChartContinuous A) : SphereChartContinuous (fun r => -A r) := by
  intro p
  apply (hA p).neg.congr
  intro z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem sphereChartContinuous_wedgeOne {k : ℕ}
    {A : ℝ → Form (SphereModel m) (Sphere m) 1} {B : ℝ → Form (SphereModel m) (Sphere m) k}
    (hA : SphereChartContinuous A) (hB : SphereChartContinuous B) :
    SphereChartContinuous (fun r => nativeWedgeOne (A r) (B r)) := by
  let E := SphereModel m
  intro p
  let C := (smulRightL ℝ E (NativeAlt E k)).comp nativeOneCovector
  let L := alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  have H := L.continuous.comp ((C.continuous.comp (hA p)).clm_apply (hB p))
  apply H.congr
  intro z
  rw [nativeInChart_wedgeOne]
  rfl

private theorem continuous_wedgeTwo_field {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {k : ℕ} {A : X → NativeAlt E 2}
    {B : X → NativeAlt E k} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => wedgeTwo (A x) (B x)) := by
  let C : (E →L[ℝ] NativeAlt E 1) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := nativeOneCovector.postcomp E
  let cur : NativeAlt E 2 →L[ℝ] E →L[ℝ] NativeAlt E 1 := curryLeftLI.toContinuousLinearMap
  let L := (smulRightL ℝ E (NativeAlt E k)).flip
  have hCl := (C.comp cur).continuous.comp hA
  have hL := L.continuous.comp hB
  let D := doubleAlt (E := E) k
  have hD : Continuous (fun x : X => (L (B x)).comp ((C.comp cur) (A x))) :=
    hL.clm_comp hCl
  have H := (D.cont.comp hD).const_smul (1/2 : ℝ)
  apply H.congr
  intro x
  rw [wedgeTwo_doubleAlt]
  rfl

theorem sphereChartContinuous_wedgeTwo {k : ℕ}
    {A : ℝ → Form (SphereModel m) (Sphere m) 2} {B : ℝ → Form (SphereModel m) (Sphere m) k}
    (hA : SphereChartContinuous A) (hB : SphereChartContinuous B) :
    SphereChartContinuous (fun r => formWedgeTwo (A r) (B r)) := by
  intro p
  apply (continuous_wedgeTwo_field (hA p) (hB p)).congr
  intro z
  rw [nativeInChart_wedgeTwo]

theorem sphereChartContinuous_regrade {k l : ℕ}
    (e : k=l) {A : ℝ → Form (SphereModel m) (Sphere m) k} (hA : SphereChartContinuous A) :
    SphereChartContinuous (fun r => regradeForm e (A r)) := by
  subst l
  exact hA

theorem sphereRadialUnscaled_inChart {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (p : Sphere m) (r : ℝ) (y : SphereModel m) :
    Form.inChart (sphereRadialUnscaled A r) p y =
      (show NativeAlt (Model (m+1)) k from A (r • sphereChartParam p y)).compContinuousLinearMap
        (fderiv ℝ (sphereChartParam p) y) := by
  have hy : y ∈ (chartAt (SphereModel m) p).target := by rw [nativeSphereChart_target]; trivial
  rw [sphereChartParam_fderiv p hy]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem sphereRadialUnscaled_chartContinuous {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (hA : Continuous (fun x => (show NativeAlt (Model (m+1)) k from A x))) :
    SphereChartContinuous (sphereRadialUnscaled A) := by
  intro p
  let E := SphereModel m
  let V := Model (m+1)
  let f := sphereChartParam p
  have hs := sphereChartParam_smooth p
  rw [nativeSphereChart_target p,contDiffOn_univ] at hs
  have hP : Continuous (fun z : ℝ × E => z.1 • f z.2) :=
    continuous_fst.smul (hs.continuous.comp continuous_snd)
  have hL : Continuous (fun z : ℝ × E => fderiv ℝ f z.2) :=
    (hs.continuous_fderiv (by simp)).comp continuous_snd
  let R : (E →L[ℝ] V) → NativeAlt V k →L[ℝ] NativeAlt E k := compContinuousLinearMapCLM
  have hR : Continuous R := continuous_compContinuousLinearMapCLM
  apply ((hR.comp hL).clm_apply (hA.comp hP)).congr
  intro z
  rw [sphereRadialUnscaled_inChart]
  rfl

theorem radialBoundaryForm_chartContinuous (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (A : AmbientEvenForms m)
    (hA : ∀ k, Continuous (fun x => (show NativeAlt (Model (m+1)) (2*k) from A k x))) :
    SphereChartContinuous (radialBoundaryForm w A) := by
  have hη : (sphereEta w).IsSmooth := (sphereConnection w hw).smooth
  apply sphereChartContinuous_neg
  apply sphereChartContinuous_wedgeOne (sphereChartContinuous_const hη)
  have hF := sphereChartContinuous_const (nativeExteriorDerivative_isSmooth _ hη)
  have HA (k : ℕ) : SphereChartContinuous (fun r => radialEvenCoeffs A r k) :=
    sphereChartContinuous_smul (sphereRadialUnscaled_chartContinuous _ (hA k)) (continuous_id.pow _)
  have H (n : ℕ) :
      SphereChartContinuous (fun r =>
        cartanBoundaryEven (sphereEta w).exteriorDerivative (radialEvenCoeffs A r) n) := by
    induction n with
    | zero => exact HA 0
    | succ n ih =>
      exact sphereChartContinuous_add (HA (n+1)) (sphereChartContinuous_wedgeTwo hF ih)
  exact H m

theorem sphereOrientedDensity_family_continuous {A : ℝ → Form (SphereModel m) (Sphere m) (m*2+1)}
    (hA : SphereChartContinuous A) :
    Continuous (fun z : ℝ × Sphere m => sphereOrientedDensity (A z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r,p⟩
  let E := SphereModel m
  let e := chartAt E p
  let b := sphereChartBasis m
  let N : ℝ × E → ℝ := fun z => topFormCoefficient b (A z.1) p z.2
  let C := outwardChartCoeff p
  let f : ℝ × Sphere m → ℝ × E := fun z => (z.1,e z.2)
  have hN : Continuous N :=
    (ContinuousAlternatingMap.apply ℝ E ℝ b).continuous.comp (hA p)
  have hF : ContinuousAt f (r,p) := continuous_fst.continuousAt.prodMk
    ((e.continuousAt (mem_chart_source E p)).comp continuous_snd.continuousAt)
  have hc : Continuous (fun z : ℝ × E => N z/C z.2) :=
    hN.div ((outwardChartCoeff_continuous p).comp continuous_snd) (fun z => outwardChartCoeff_ne_zero p z.2)
  apply (hc.continuousAt.comp hF).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    (e.open_source.mem_nhds (mem_chart_source E p))] with z hz
  have h := sphereTopCoeff_density (A z.1) p (e z.2)
  change N (f z) = sphereOrientedDensity (A z.1) (e.symm (e z.2)) * C (e z.2) at h
  rw [e.left_inv hz] at h
  change _ = N (f z) / C (e z.2)
  rw [h,mul_div_cancel_right₀ _ (outwardChartCoeff_ne_zero p (e z.2))]

theorem sphereOrientedIntegral_family_continuous {A : ℝ → Form (SphereModel m) (Sphere m) (m*2+1)}
    (hA : SphereChartContinuous A) :
    Continuous (fun r => sphereOrientedIntegral (A r)) := by
  haveI : IsFiniteMeasure (sphereArea m) := by unfold sphereArea; infer_instance
  have h := continuous_parametric_integral_of_continuous (μ := sphereArea m)
    (f := fun r q => sphereOrientedDensity (A r) q) (sphereOrientedDensity_family_continuous hA) isCompact_univ
  simpa only [Measure.restrict_univ,sphereOrientedIntegral] using h

end CannasHarness.Smooth.NativeCartanBoundary

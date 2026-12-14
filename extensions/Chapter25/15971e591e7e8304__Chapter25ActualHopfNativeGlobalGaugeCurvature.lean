import CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature

/-! Original §25.5 exercise (b), now on the actual glued base
curvature of every smooth connection. Observing pullbacks only
on genuine original clock targets detects any base tensor:
every point and tangent pair is reached by a true clock lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGlobalGaugeCurvature
open Bundle Set Function Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
open CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

private theorem baseParam_smooth (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem clockValue_projects (i : Fin 2) (a : ℝ) (p : ℂ × ℝ) :
    actualHopfRound (actualHopfGaugeClockPoint i a p) = actualHopfBaseCapParam i p.1 := by
  change actualHopfRound ((actualHopfCapClockChart i a).symm p).val = _
  rw [actualHopfCapClockChart_inverse]
  exact actualHopfCapParam_projects i p

private theorem clockDerivative_projects (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    (mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
      (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s) : ℂ) =
    mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1 := by
  let Z := actualHopfGaugeClockPoint i a
  let B := actualHopfBaseCapParam i
  have hZ : ContMDiff IBR IT ∞ Z :=
    (contMDiff_subtype_val (U := hopfCapTotalOpen i)).comp
      (actualHopfCapClockChart_inverse_contMDiff i a)
  have hF : MDifferentiableAt IBR IB (Prod.fst : ℂ × ℝ → ℂ) p := mdifferentiableAt_fst
  have h₁ := mfderiv_comp_apply (f := Z) (g := actualHopfRound) p
    (actualHopfRound_contMDiff.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) s
  have h₂ := mfderiv_comp_apply (f := (Prod.fst : ℂ × ℝ → ℂ)) (g := B) p
    ((baseParam_smooth i).mdifferentiableAt (by simp)) hF s
  rw [mfderiv_fst] at h₂
  change mfderiv IBR IB (B ∘ Prod.fst) p s = mfderiv IB IB B p.1 s.1 at h₂
  have he : actualHopfRound ∘ Z = B ∘ Prod.fst := funext (clockValue_projects i a)
  rw [he] at h₁
  exact h₁.symm.trans h₂

private theorem nativeCapInverse_derivative (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i)
    (u : TangentSpace IB b) :
    (mfderiv IB IB (actualHopfBaseCapParam i) (actualCapStereo i b)
      (mfderiv IB IB (actualCapStereo i) b u) : ℂ) = u := by
  let B := actualHopfBaseCapParam i
  let S : HopfS2 → ℂ := actualCapStereo i
  have hS : ContMDiffAt IB IB ∞ S b :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
      ((actualCapStereo_source i).symm ▸ hb)
  have he : B ∘ S =ᶠ[𝓝 b] (id : HopfS2 → HopfS2) := by
    filter_upwards [(actualCaps_open i).mem_nhds hb] with x hx
    exact congrArg Subtype.val (actualCapStereo_inverse_left i ⟨x,hx⟩)
  have hm : mfderiv IB IB (B ∘ S) b = mfderiv IB IB id b := he.mfderiv_eq
  have h := mfderiv_comp_apply (f := S) (g := B) b
    ((baseParam_smooth i).mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)) u
  rw [hm,mfderiv_id] at h
  exact h.symm

/-- The literal base pullback evaluated on genuine native clock vectors. -/
def actualHopfObserveBaseTensor (K : ActualHopfBaseTwoCovector)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) : ℝ :=
  let Z := actualHopfGaugeClockPoint i a
  K (actualHopfRound (Z p))
    (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p u))
    (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p v))

/-- All actual base tangent pairs can be observed inside an actual
clock target. No equality on hypothetical points outside the chart
is needed to detect the tensor. -/
theorem actualHopfObserveBaseTensor_detects (K L : ActualHopfBaseTwoCovector)
    (h : ∀ (i : Fin 2) (a : ℝ) (p : ℂ × ℝ),
      p ∈ (actualHopfCapClockChart i a).target → ∀ u v : ℂ × ℝ,
      actualHopfObserveBaseTensor K i a p u v = actualHopfObserveBaseTensor L i a p u v) :
    K = L := by
  funext b
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨z,hz⟩ := actualHopfRound_surjective b
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with H|H
    · exact ⟨0,H⟩
    · exact ⟨1,H⟩
  let z' : hopfCapTotalOpen i := ⟨z,by
    change actualHopfRound z ∈ cap i
    exact hz.symm ▸ hi⟩
  obtain ⟨a,ha⟩ := actualHopfCapClockChart_cover i z'
  let e := actualHopfCapClockChart i a
  let p : ℂ × ℝ := e z'
  let Z := actualHopfGaugeClockPoint i a
  have hp : p ∈ e.target := e.map_source ha
  have hZ : Z p = z := congrArg Subtype.val (e.left_inv ha)
  have hb : actualHopfRound (Z p) = b := (congrArg actualHopfRound hZ).trans hz
  have hB : actualHopfBaseCapParam i p.1 = b := (clockValue_projects i a p).symm.trans hb
  have hw : p.1 = actualCapStereo i b := (actualCapStereo_inverse_right i p.1).symm.trans
    (congrArg (fun x : HopfS2 => actualCapStereo i x) hB)
  let V (s : ℂ × ℝ) : ℂ :=
    mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s)
  let J : ℂ →L[ℝ] ℂ := mfderiv IB IB (actualCapStereo i) b
  let U₀ : ℂ × ℝ := (J u,0)
  let V₀ : ℂ × ℝ := (J v,0)
  have hV (s : TangentSpace IB b) :
      V (J s,0) = s :=
    (clockDerivative_projects i a p (J s,0)).trans
      ((congrArg (fun w : ℂ => (mfderiv IB IB (actualHopfBaseCapParam i) w (J s) : ℂ)) hw).trans
        (nativeCapInverse_derivative i b hi s))
  have hU : V U₀ = u := hV u
  have hW : V V₀ = v := hV v
  have E (M : ActualHopfBaseTwoCovector) :
      actualHopfObserveBaseTensor M i a p U₀ V₀ = M b u v := by
    change M (actualHopfRound (Z p)) (V U₀) (V V₀) = _
    exact (congrArg₂ (fun x y : ℂ => M (actualHopfRound (Z p)) x y) hU hW).trans
      (congrArg (fun x : HopfS2 => M x u v) hb)
  exact (E K).symm.trans ((h i a p hp U₀ V₀).trans (E L))

/-- Gauge invariance of the actual already glued curvature on the
original base, not only equality of observations in clock coordinates. -/
theorem actualHopfAnyGlobalBaseCurvature_gauge_invariant (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f) :
    actualHopfAnyGlobalBaseCurvature
        (actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A) =
      actualHopfAnyGlobalBaseCurvature A := by
  let B := actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A
  have hB : HopfActualNativeSmoothConnection B := actualHopfAnyConnectionGauge_preserves A hA f hf
  apply actualHopfObserveBaseTensor_detects
  intro i a p _ u v
  exact (actualHopfAnyClockExterior_eq_global_base_pullback B hB i a p u v).symm.trans
    ((actualHopfAnyGaugeClockExterior_invariant A hA f hf i a p u v).trans
      (actualHopfAnyClockExterior_eq_global_base_pullback A hA i a p u v))

#print axioms actualHopfObserveBaseTensor_detects
#print axioms actualHopfAnyGlobalBaseCurvature_gauge_invariant
end CannasHarness.Chapter25ActualHopfNativeGlobalGaugeCurvature

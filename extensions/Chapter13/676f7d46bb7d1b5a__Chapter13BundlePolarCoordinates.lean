import CannasHarness.Chapter13BundleMetricConstruction
import CannasHarness.Chapter13BundlePolarLinear

/-! # Actual bundle coefficients of the polar construction
The same original linear bundle atlas supplies both metric and symplectic
coefficients. Their polar field is smooth on the genuine open atlas domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch13BundlePolarCoordinates
open Ch13Bundle Ch13BundleMetricConstruction Ch13BundlePolarLinear
  Ch13NativeMetricOperator Ch13RawTwoFormPairing Ch13PolarOperatorRoot
  Ch13PolarRootAlgebra Ch13VariableMetricPolar Ch13FixedPolar
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)
local notation "HF" => Hilbert F

def metricCoefficients (g : SmoothBundleMetric (E := E) (F := F) B) (a x : M) : BilinModel F :=
  let e := trivializationAt F B a
  (g.pairing x).bilinearComp (e.symmL ℝ x) (e.symmL ℝ x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ F] in
theorem metricCoefficients_smooth (g : SmoothBundleMetric (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,BilinModel F) ∞ (metricCoefficients B g a)
      (trivializationAt F B a).baseSet := by
  let e := trivializationAt F B a
  let eh := trivializationAt (BilinModel F) (BilinBundle B) a
  have hbase : eh.baseSet = e.baseSet := by
    ext x
    simp [eh,e,hom_trivializationAt]
  have hs := (eh.contMDiffOn_section_iff e.open_baseSet (by rw [hbase])).mp g.smooth.contMDiffOn
  apply hs.congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact (bilin_trivialization_eval B g.pairing a x hx u v).symm

/-- The actual atlas frame from the fixed Hilbert model to the original fiber. -/
def frame (a x : M) (hx : x ∈ (trivializationAt F B a).baseSet) : HF ≃L[ℝ] B x :=
  (modelEquiv (E := F)).symm.trans ((trivializationAt F B a).continuousLinearEquivAt ℝ x hx).symm

theorem frame_apply (a x : M) (hx : x ∈ (trivializationAt F B a).baseSet) (u : HF) :
    frame B a x hx u = (trivializationAt F B a).symmL ℝ x ((modelEquiv (E := F)).symm u) := rfl

theorem frame_symm_apply (a x : M) (hx : x ∈ (trivializationAt F B a).baseSet) (v : B x) :
    (frame B a x hx).symm v = (modelEquiv (E := F))
      ((trivializationAt F B a).continuousLinearMapAt ℝ x v) := by
  change (modelEquiv (E := F))
    ((trivializationAt F B a).continuousLinearEquivAt ℝ x hx v) = _
  rw [(trivializationAt F B a).coe_continuousLinearEquivAt_eq hx]

/-- Continuous bilinear pullback in a fixed model is a genuinely smooth map. -/
theorem fixedPullback_smooth {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : H →L[ℝ] V) :
    ContDiff ℝ ∞ (fun b : V →L[ℝ] V →L[ℝ] ℝ => b.bilinearComp L L) := by
  let T : (V →L[ℝ] ℝ) →L[ℝ] H →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ H V ℝ).flip L
  have h1 : ContDiff ℝ ∞ (fun b : V →L[ℝ] V →L[ℝ] ℝ => b.comp L) :=
    contDiff_id.clm_comp contDiff_const
  have h2 : ContDiff ℝ ∞ (fun b : V →L[ℝ] V →L[ℝ] ℝ => T.comp (b.comp L)) :=
    contDiff_const.clm_comp h1
  exact h2

/-- Riesz depends smoothly on the actual pairing, without supplied smooth
operator data. -/
theorem riesz_smooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : ContDiff ℝ ∞ (riesz (H := H)) := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  exact contDiff_const.clm_comp contDiff_id

def chartG (g : SmoothBundleMetric (E := E) (F := F) B) (a x : M) : Op HF :=
  riesz ((metricCoefficients B g a x).bilinearComp
    (modelEquiv (E := F)).symm.toContinuousLinearMap
    (modelEquiv (E := F)).symm.toContinuousLinearMap)
def chartW (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M) : Op HF :=
  riesz (twoFormFlat ((formInTrivialization B w.form a x).compContinuousLinearMap
    (modelEquiv (E := F)).symm.toContinuousLinearMap))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem chartG_eq (g : SmoothBundleMetric (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) :
    chartG B g a x = modelG (frame B a x hx) (g.pairing x) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change metricPair (chartG B g a x) u v =
    metricPair (modelG (frame B a x hx) (g.pairing x)) u v
  rw [modelG_pair]
  change inner ℝ (riesz _ u) v = _
  rw [riesz_pair]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartW_eq (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) :
    chartW B w a x = modelW (frame B a x hx) (w.form x) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [modelW_pair]
  change inner ℝ (riesz _ u) v = _
  rw [riesz_pair,twoFormFlat_apply]
  simp only [formInTrivialization,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (w.form x)
  funext i
  fin_cases i <;> rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartG_smooth (g : SmoothBundleMetric (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,Op HF) ∞ (chartG B g a) (trivializationAt F B a).baseSet :=
  riesz_smooth.contMDiff.comp_contMDiffOn
    ((fixedPullback_smooth (modelEquiv (E := F)).symm.toContinuousLinearMap).contMDiff.comp_contMDiffOn
      (metricCoefficients_smooth B g a))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartW_smooth (w : SymplecticVectorBundle (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,Op HF) ∞ (chartW B w a) (trivializationAt F B a).baseSet := by
  let L : HF →L[ℝ] F := (modelEquiv (E := F)).symm.toContinuousLinearMap
  let T : TwoForm F →L[ℝ] TwoForm HF :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L
  have hT : ContMDiffOn IE 𝓘(ℝ,TwoForm HF) ∞
      (fun x => T (formInTrivialization B w.form a x))
      (trivializationAt F B a).baseSet := T.contMDiff.comp_contMDiffOn (w.smooth a)
  let Flat : TwoForm HF →L[ℝ] BilinModel HF := twoFormFlat (E := HF)
  have hFlat : ContMDiff 𝓘(ℝ,TwoForm HF) 𝓘(ℝ,BilinModel HF) ∞ Flat :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := TwoForm HF) (F := BilinModel HF) (n := ∞) Flat
  have hB : ContMDiffOn IE 𝓘(ℝ,BilinModel HF) ∞
      (fun x => twoFormFlat (E := HF) (T (formInTrivialization B w.form a x)))
      (trivializationAt F B a).baseSet :=
    hFlat.comp_contMDiffOn hT
  have hc : ContMDiffOn IE 𝓘(ℝ,Op HF) ∞
      (fun x => riesz (twoFormFlat (E := HF) (T (formInTrivialization B w.form a x))))
      (trivializationAt F B a).baseSet := riesz_smooth.contMDiff.comp_contMDiffOn hB
  exact hc

omit [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem chartG_positive (g : SmoothBundleMetric (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) : SymmetricPositive (chartG B g a x) := by
  rw [chartG_eq B g a x hx]
  exact modelG_positive _ _ (g.positive x).1 (g.positive x).2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartW_skew_inj (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) :
    SkewOp (chartW B w a x) ∧ Function.Injective (chartW B w a x) := by
  rw [chartW_eq B w a x hx]
  exact modelW_skew_inj _ _ (w.nondegenerate x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The canonical actual polar map is smooth on any manifold parameter
space once the genuine metric/skew/injectivity locus is checked. -/
theorem chartPolar_smooth (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,Op HF) ∞
      (fun x => metricPolarJ (chartG B g a x) (chartW B w a x))
      (trivializationAt F B a).baseSet := by
  let S : Set (Op HF × Op HF) := {p | SymmetricPositive p.1 ∧ SkewOp p.2 ∧ Function.Injective p.2}
  have hp : ContDiffOn ℝ ∞ (fun p : Op HF × Op HF => metricPolarJ p.1 p.2) S :=
    metricPolarJ_contDiffOn contDiff_fst.contDiffOn contDiff_snd.contDiffOn
      (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  let pair : M → Op HF × Op HF := fun x => (chartG B g a x,chartW B w a x)
  let Phi : (Op HF × Op HF) → Op HF := fun p => metricPolarJ p.1 p.2
  have hpair : ContMDiffOn IE 𝓘(ℝ,Op HF × Op HF) ∞ pair
      (trivializationAt F B a).baseSet :=
    (chartG_smooth B g a).prodMk_space (chartW_smooth B w a)
  have hPhi : ContMDiffOn 𝓘(ℝ,Op HF × Op HF) 𝓘(ℝ,Op HF) ∞ Phi S := hp.contMDiffOn
  have hmaps : MapsTo pair (trivializationAt F B a).baseSet S := fun x hx =>
    ⟨chartG_positive B g a x hx,(chartW_skew_inj B w a x hx).1,
      (chartW_skew_inj B w a x hx).2⟩
  have hc : ContMDiffOn IE 𝓘(ℝ,Op HF) ∞ (Phi ∘ pair)
      (trivializationAt F B a).baseSet := hPhi.comp hpair hmaps
  exact hc

end CannasHarness.Smooth.Ch13BundlePolarCoordinates

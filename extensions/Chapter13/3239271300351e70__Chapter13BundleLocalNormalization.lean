import CannasHarness.Chapter13BundlePolarCoordinates
import CannasHarness.Chapter13ManifoldSymplecticGauge
import CannasHarness.Chapter13FormPullbackSmooth

/-! # Native local symplectic normalization in the original bundle model
The smooth model congruence and its genuine neighborhood are constructed
from the actual symplectic coefficients. No adapted frame is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleLocalNormalization
open Ch13Bundle Ch13BundlePolarCoordinates Ch13BundlePolarLinear
  Ch13NativeMetricOperator Ch13RawTwoFormPairing Ch13PolarOperatorRoot
  Ch13FixedPolar Ch13LocalSymplecticGauge Ch13ManifoldSymplecticGauge
  Ch13FormPullbackSmooth
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)
local notation "HF" => Hilbert F

omit [FiniteDimensional ℝ F] in
theorem coefficient_nondegenerate (w : SymplecticVectorBundle (E := E) (F := F) B)
    (a x : M) (hx : x ∈ (trivializationAt F B a).baseSet) (u : F)
    (hu : ∀ v : F, formInTrivialization B w.form a x ![u,v] = 0) : u = 0 := by
  let e := trivializationAt F B a
  have hzero : e.symmL ℝ x u = 0 := by
    apply w.nondegenerate x
    intro z
    have hz := hu (e.continuousLinearMapAt ℝ x z)
    change (w.form x).compContinuousLinearMap (e.symmL ℝ x) ![u,e.continuousLinearMapAt ℝ x z] = 0 at hz
    rw [pullback_eval,e.symmL_continuousLinearMapAt hx] at hz
    exact hz
  have hc := congrArg (e.continuousLinearMapAt ℝ x) hzero
  rw [e.continuousLinearMapAt_symmL hx,map_zero] at hc
  exact hc

theorem chartW_pair (w : SymplecticVectorBundle (E := E) (F := F) B)
    (a x : M) (u v : F) :
    inner ℝ (chartW B w a x (modelEquiv (E := F) u)) (modelEquiv (E := F) v) =
      formInTrivialization B w.form a x ![u,v] := by
  rw [chartW,riesz_pair,twoFormFlat_apply,pullback_eval]
  change formInTrivialization B w.form a x
    ![(modelEquiv (E := F)).symm (modelEquiv (E := F) u),
      (modelEquiv (E := F)).symm (modelEquiv (E := F) v)] = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

/-- Actual model operators pulling the varying form back to its value at a. -/
def normalization (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M) : F →L[ℝ] F :=
  (modelEquiv (E := F)).symm.toContinuousLinearMap.comp
    ((gauge (chartW B w a a) (chartW B w a x)).comp (modelEquiv (E := F)).toContinuousLinearMap)

theorem normalization_pair (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet)
    (hi : (intertwiner (chartW B w a a) (chartW B w a x)).IsInvertible) (u v : F) :
    formInTrivialization B w.form a x ![normalization B w a x u,normalization B w a x v] =
      formInTrivialization B w.form a a ![u,v] := by
  have h0 := chartW_skew_inj B w a a (mem_baseSet_trivializationAt F B a)
  have hxW := chartW_skew_inj B w a x hx
  rw [← chartW_pair B w a x,← chartW_pair B w a a]
  have hN (z : F) : modelEquiv (E := F) (normalization B w a x z) =
      gauge (chartW B w a a) (chartW B w a x) (modelEquiv (E := F) z) := by
    change modelEquiv (E := F) ((modelEquiv (E := F)).symm _) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hN u,hN v]
  exact gauge_pair _ _ h0.1 h0.2 hxW.1 hxW.2 hi _ _

theorem normalization_isInvertible (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet)
    (hi : (intertwiner (chartW B w a a) (chartW B w a x)).IsInvertible) :
    (normalization B w a x).IsInvertible := by
  have h0 := chartW_skew_inj B w a a (mem_baseSet_trivializationAt F B a)
  have hxW := chartW_skew_inj B w a x hx
  have hg := gauge_isInvertible _ _ h0.1 h0.2 hxW.1 hxW.2 hi
  have hL : ((modelEquiv (E := F)) : F →L[ℝ] HF).IsInvertible := ⟨modelEquiv (E := F),rfl⟩
  have hLi : ((modelEquiv (E := F)).symm : HF →L[ℝ] F).IsInvertible := ⟨(modelEquiv (E := F)).symm,rfl⟩
  exact hLi.comp (hg.comp hL)

/-- A genuine open adapted neighborhood, including the smooth congruence,
its invertibility, and exact equality of the original alternating forms. -/
theorem normalized_neighborhood (w : SymplecticVectorBundle (E := E) (F := F) B) (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ⊆ (trivializationAt F B a).baseSet ∧
      ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (normalization B w a) U ∧
      (∀ x ∈ U, (normalization B w a x).IsInvertible) ∧
      ∀ x ∈ U, ∀ u v : F,
        formInTrivialization B w.form a x ![normalization B w a x u,normalization B w a x v] =
          formInTrivialization B w.form a a ![u,v] := by
  have hSk := fun x hx => (chartW_skew_inj B w a x hx).1
  have hi := fun x hx => (chartW_skew_inj B w a x hx).2
  obtain ⟨U,hU,haU,hsub,hInv⟩ := invertible_neighborhood
    (trivializationAt F B a).open_baseSet (mem_baseSet_trivializationAt F B a)
    (chartW_smooth B w a) hSk hi
  have hG : ContMDiffOn IE 𝓘(ℝ,Op HF) ∞
      (fun x => gauge (chartW B w a a) (chartW B w a x)) U :=
    gauge_smooth _ ((chartW_smooth B w a).mono hsub)
      (fun x hx => hSk x (hsub hx)) (fun x hx => hi x (hsub hx)) hInv
  have hN : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (normalization B w a) U :=
    contMDiffOn_const.clm_comp (hG.clm_comp contMDiffOn_const)
  exact ⟨U,hU,haU,hsub,hN,
    fun x hx => normalization_isInvertible B w a x (hsub hx) (hInv x hx),
    fun x hx => normalization_pair B w a x (hsub hx) (hInv x hx)⟩

end CannasHarness.Smooth.Ch13BundleLocalNormalization

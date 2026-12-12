import CannasHarness.Chapter27ActualHW21RealMomentHessianKernel
import CannasHarness.Chapter27ActualHW21OriginalInvariantCompatibleJ
import CannasHarness.Chapter27ActualHW21HessianSpectralParity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Metric Hessian and its signed spectra for the genuine scalar moment
function of any real direction. The almost-complex structure and the
Riemannian metric are the actual globally constructed original ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21HessianEven
open Ch27HW21ArbitraryFixed Ch27HW21OriginalFixed Ch27HW21RealHessian
open Ch27HW21NativePolar Ch27HW21InvariantMetric Ch06RiemannianCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "V" => (K → ℝ)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "OP" => E →L[ℝ] E
local notation "CPD" => PartialDiffeomorph IM IM M E ∞
local notation "JM" => ((p : M) → TangentSpace IM p →L[ℝ] TangentSpace IM p)
local instance hw21MetricHessianTorusAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Differentiating true equivariance of the global compatible field
at a fixed point yields commutation with the actual tangent generator. -/
theorem hw21RealTangentGenerator_commutesJ (ψ : SmoothAction D T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x))
    (J : JM) (hEq : ∀ (g : T) (q : M) (u : E),
      J (ψ.action g q) (mfderiv IM IM (ψ.action g) q u) = mfderiv IM IM (ψ.action g) q (J q u))
    (u : E) :
    J p (hw21RealTangentGenerator ψ x p u) = hw21RealTangentGenerator ψ x p (J p u) := by
  let A : OP := J p
  let R := hw21RealTangentAction ψ x p
  have he : (fun t : ℝ => A (R t u)) = fun t : ℝ => R t (A u) := by
    funext t
    have h := hEq (hw21RealLine x t) p u
    have hp' : ψ.action (hw21RealLine x t) p = p := hp ⟨_,hw21RealLine_mem_closure x t⟩
    change (show OP from J (ψ.action (hw21RealLine x t) p)) (R t u) = R t (A u) at h
    rwa [hp'] at h
  have hL := A.hasFDerivAt.comp_hasDerivAt 0 (hw21RealTangentGenerator_evalJet ψ x p hp u)
  have hR := hw21RealTangentGenerator_evalJet ψ x p hp (A u)
  exact hL.deriv.symm.trans ((congrArg (fun f : ℝ → E => deriv f 0) he).trans hR.deriv)

variable [FiniteDimensional ℝ E]

/-- The real operator which is the actual metric Hessian at the critical
point; the signed scalar form is proved below, not part of the definition. -/
def hw21OriginalRealMetricHessian (ψ : SmoothAction D T E M) (x : V) (p : M) (J : JM) : OP :=
  (show OP from J p).comp (hw21RealTangentGenerator ψ x p)

structure HW21ActualMetricHessianAt (ψ : SmoothAction D T E M)
    (μ : M → D →L[ℝ] ℝ) (x : V) (p : M)
    (J : JM) (g : SmoothRiemannianMetric E M) (C : CPD) : Prop where
  source : p ∈ C.source
  center : C p = 0
  inverse_center : C.symm 0 = p
  identity_jet : (mfderiv IM IM C p : OP) = ContinuousLinearMap.id ℝ E
  pairing : ∀ u v : E, (g.metric p).bilinear (hw21OriginalRealMetricHessian ψ x p J u) v =
    fderiv ℝ (fderiv ℝ (fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x))) 0 u v
  selfAdjoint : ∀ u v : E, (g.metric p).bilinear (hw21OriginalRealMetricHessian ψ x p J u) v =
    (g.metric p).bilinear u (hw21OriginalRealMetricHessian ψ x p J v)
  commutesJ : ∀ u : E, hw21OriginalRealMetricHessian ψ x p J (J p u) =
    J p (hw21OriginalRealMetricHessian ψ x p J u)
  generator_sign : ∀ u : E, hw21RealTangentGenerator ψ x p u =
    -(J p (hw21OriginalRealMetricHessian ψ x p J u))
  kernel_exact : (hw21OriginalRealMetricHessian ψ x p J).toLinearMap.ker =
    hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p

variable [T2Space M]

theorem hw21ActualRealMetricHessianAt (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (x : V) (p : M)
    (hCrit : (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0)
    (J : JM) (g : SmoothRiemannianMetric E M) (hJ : ∀ u : E, J p (J p u) = -u)
    (hg : ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v))
    (hEq : ∀ (a : T) (q : M) (u : E),
      J (ψ.action a q) (mfderiv IM IM (ψ.action a) q u) = mfderiv IM IM (ψ.action a) q (J q u)) :
    ∃ C : CPD, HW21ActualMetricHessianAt ψ μ x p J g C := by
  let A : OP := J p
  let B := hw21RealTangentGenerator ψ x p
  let S := hw21OriginalRealMetricHessian ψ x p J
  let X := actualStockPeriodExponentialJet x
  let G := hw21RealClosureGroup x
  have hp : p ∈ hw21SubgroupFix ψ G := (hw21RealMomentCritical_actual ψ w μ hμ x p).mp hCrit
  obtain ⟨C,hCp,hC0,hIn,hJet,hF,hKer⟩ := hw21RealMomentHessianKernel ψ w μ hμ x p hCrit
  let f : E → ℝ := fun y => μ (C.symm y) X
  let H := fderiv ℝ (fderiv ℝ f) 0
  have hJ₀ (u : E) : A (A u) = -u := hJ u
  have hA (u v : E) : (g.metric p).bilinear (A u) v = Form.eval₂ w.form p u v := by
    rw [(g.metric p).symmetric (A u) v,hg]
    have hV : (J p) (A u) = -u := hJ₀ u
    rw [hV]
    let W : NativeTwoForm E := w.form p
    change W ![v,-u] = W ![u,v]
    rw [←hw21FormFlat_eval W v (-u),←hw21FormFlat_eval W u v,map_neg,hw21FormFlat_skew W u v]
  have hPair (u v : E) : (g.metric p).bilinear (S u) v = H u v :=
    (hA (B u) v).trans (hF u v).symm
  have h0 : (0:E) ∈ C.target := hC0 ▸ C.map_source hCp
  have hFsm : ContMDiff IM IR ∞ (fun q : M => μ q X) := hμ.smooth.clm_apply contMDiff_const
  have hInv : ContMDiffAt IM IM ∞ C.symm 0 :=
    (C.contMDiffOn_invFun 0 h0).contMDiffAt (C.open_target.mem_nhds h0)
  have hf : ContDiffAt ℝ ∞ f 0 := (hFsm.contMDiffAt.comp 0 hInv).contDiffAt
  have hs : IsSymmSndFDerivAt ℝ f 0 := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have hS (u v : E) : (g.metric p).bilinear (S u) v = (g.metric p).bilinear u (S v) := by
    rw [hPair u v,(g.metric p).symmetric u (S v),hPair v u]
    exact hs u v
  have hComm (u : E) : S (A u) = A (S u) := by
    have hb : A (B u) = B (A u) := hw21RealTangentGenerator_commutesJ ψ x p hp J hEq u
    exact congrArg A hb.symm
  have hSign (u : E) : B u = -(A (S u)) := by
    change B u = -(A (A (B u)))
    rw [hJ₀,neg_neg]
  have hK : S.toLinearMap.ker = H.ker := by
    ext u
    change S u = 0 ↔ H u = 0
    constructor
    · intro hu
      apply ContinuousLinearMap.ext
      intro v
      have hv := (hPair u v).symm
      rw [hu,map_zero,LinearMap.zero_apply] at hv
      exact hv
    · intro hu
      by_contra h
      have hh := (g.metric p).positive (S u) h
      rw [hPair,hu] at hh
      exact (lt_irrefl (0:ℝ) hh)
  exact ⟨C,hCp,hC0,hIn,hJet,hPair,hS,hComm,hSign,hK.trans hKer⟩

variable [CompactSpace M]

/-- For the same actual metric Hessian, the zero, positive and negative
spectral spaces, and every individual real eigenspace, have even dimension. -/
theorem hw21OriginalRealMoment_evenSpectra (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hψ : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ) :
    ∃ (J : JM) (g : SmoothRiemannianMetric E M),
      (∀ p : M, ∀ u : E, J p (J p u) = -u) ∧
      (∀ p : M, ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v)) ∧
      ∀ (x : V) (p : M),
        (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0 →
        ∃ C : CPD, HW21ActualMetricHessianAt ψ μ x p J g C ∧
          let S := (hw21OriginalRealMetricHessian ψ x p J).toLinearMap
          Even (Module.finrank ℝ S.ker) ∧
          Even (Module.finrank ℝ (hw21HessianNegative S)) ∧
          Even (Module.finrank ℝ (hw21HessianPositive S)) ∧
          (∀ a : ℝ, Even (Module.finrank ℝ ((S - a • LinearMap.id).ker))) ∧
          (S.ker ⊔ hw21HessianPositive S) ⊔ hw21HessianNegative S = ⊤ := by
  obtain ⟨J,g,_hSm,hJ,hg,hEq⟩ := hw21OriginalInvariantCompatibleJ ψ w hψ
  refine ⟨J,g,hJ,hg,?_⟩
  intro x p hCrit
  obtain ⟨C,hC⟩ := hw21ActualRealMetricHessianAt ψ w μ hμ x p hCrit J g (hJ p) (hg p) hEq
  let S := (hw21OriginalRealMetricHessian ψ x p J).toLinearMap
  have hEven (I : Set ℝ) := hw21HessianSpectralBand_even S (J p).toLinearMap (hJ p) hC.commutesJ I
  refine ⟨C,hC,?_,hEven (Iio 0),hEven (Ioi 0),?_,?_⟩
  · have h := hEven {0}
    rwa [hw21Hessian_singletonBand,zero_smul,sub_zero] at h
  · intro a
    have h := hEven {a}
    rwa [hw21Hessian_singletonBand] at h
  · exact hw21Hessian_spectralSplit (E := E) (g.metric p).bilinear S (g.metric p).symmetric (g.metric p).positive hC.selfAdjoint

#print axioms hw21RealTangentGenerator_commutesJ
#print axioms hw21ActualRealMetricHessianAt
#print axioms hw21OriginalRealMoment_evenSpectra
end CannasHarness.Smooth.Ch27HW21HessianEven

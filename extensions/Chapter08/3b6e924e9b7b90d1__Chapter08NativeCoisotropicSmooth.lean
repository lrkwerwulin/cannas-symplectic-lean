import CannasHarness.Chapter08NativeCoisotropicLinear
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeCoisotropicSmooth
open Ch08CoisotropicRelativeAlgebra Ch08CoisotropicRelativeOperators Ch08CoisotropicRelativeCovariance
open Ch08CoisotropicTangentProjector Ch08NativeCoisotropicLinear
open Ch13RawTwoFormPairing Ch09NormalChartData Ch09NormalChartMetric Ch09NormalNativeSolver
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ E) := inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ E) := inferInstance
local instance opNorm : NormedAddCommGroup (E→L[ℝ]E) := inferInstance
local instance opSpace : NormedSpace ℝ (E→L[ℝ]E) := inferInstance
local instance pairNorm : NormedAddCommGroup (Pairing E) := inferInstance
local instance pairSpace : NormedSpace ℝ (Pairing E) := inferInstance

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem metric_frame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p q : N) (hq : q∈patch S p) :
    G S g p q=pull (nativeMetric g (S.inclusion q)) (frameE S p q hq) := by
  ext u v
  rw [G,metricFlatChart_frame g (S.inclusion p) (S.inclusion q) hq.2]
  rfl

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem flat_frame (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (p q : N) (hq : q∈patch S p) :
    twoFormFlat (W S w p q)=pull (nativeFlat w (S.inclusion q)) (frameE S p q hq) := by
  ext u v
  rw [twoFormFlat_apply,W_frame S w p q hq,pull_apply,nativeFlat_eval]
  change w.form (S.inclusion q) (fun j : Fin 2 => frameE S p q hq ((![u,v] : Fin 2→E) j))=
    w.form (S.inclusion q) ![frameE S p q hq u,frameE S p q hq v]
  congr 1
  funext j
  fin_cases j <;> rfl

omit [T2Space M] in
theorem tangent_frame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p q : N) (hq : q∈patch S p) :
    tangentProj (G S g p q) (D S p q)=conjugate (nativeP S g q) (frameE S p q hq) := by
  rw [metric_frame S g p q hq,D_frame S p q hq]
  exact tangentProj_covariance (nativeMetric g (S.inclusion q))
    (Ch08NativeCoisotropicLinear.nativeD S q) (nativeMetric_positive g (S.inclusion q))
    (S.closedEmbedding.1.2 q) (frameE S p q hq) (frameF S p q hq)

omit [T2Space M] in
/-- Actual original native coefficients equal the PROVED smooth
fixed-chart formula; no operator family is substituted as data. -/
theorem relative_coefficients (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p q : N) (hq : q∈patch S p) :
    Ch08SmoothPrescribedNormalMap.coefficients S (relative S g w₀ w₁ hc hr) (S.inclusion p) q=
      relativeMap (twoFormFlat (W S w₀ p q)) (twoFormFlat (W S w₁ p q))
        (tangentProj (G S g p q) (D S p q)) := by
  rw [Ch08NativeRelativeLinear.coefficients_frame S _ p q hq,relative_map]
  ext v
  apply (frameE S p q hq).injective
  change frameE S p q hq ((frameE S p q hq).symm
    (relativeMap (nativeFlat w₀ (S.inclusion q)) (nativeFlat w₁ (S.inclusion q))
      (nativeP S g q) (frameE S p q hq v)))=_
  rw [(frameE S p q hq).apply_symm_apply]
  rw [flat_frame S w₀ p q hq,flat_frame S w₁ p q hq,tangent_frame S g p q hq]
  exact (relativeMap_covariance _ _ _ (nativeFlat_invertible w₀ _) (nativeFlat_invertible w₁ _)
    (frameE S p q hq) v).symm

/-- The actual canonical relative extension is smoothly varying in
TRUE native ambient charts; characteristic-kernel frames are NOT inputs. -/
theorem relative_centered_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞
      (Ch08SmoothPrescribedNormalMap.coefficients S (relative S g w₀ w₁ hc hr) (S.inclusion p)) p := by
  have hFlat : ContDiff ℝ ∞ (fun A : TwoForm E => twoFormFlat A) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (twoFormFlat (E := E))
  have hA : ContMDiffAt IF 𝓘(ℝ,Pairing E) ∞ (fun q => twoFormFlat (W S w₀ p q)) p :=
    hFlat.contMDiff.contMDiffAt.comp p (W_smoothAt_center S w₀ p)
  have hB : ContMDiffAt IF 𝓘(ℝ,Pairing E) ∞ (fun q => twoFormFlat (W S w₁ p q)) p :=
    hFlat.contMDiff.contMDiffAt.comp p (W_smoothAt_center S w₁ p)
  have hP : ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun q => tangentProj (G S g p q) (D S p q)) p := by
    apply (contMDiffAt_const.sub (Ch09GeneralNormalChartData.projector_smoothAt_patch S g p p
      (patch_center S p))).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hAi : (twoFormFlat (W S w₀ p p)).IsInvertible := by
    rw [flat_frame S w₀ p p (patch_center S p)]
    exact pull_isInvertible _ (nativeFlat_invertible w₀ _) _
  have hBi : (twoFormFlat (W S w₁ p p)).IsInvertible := by
    rw [flat_frame S w₁ p p (patch_center S p)]
    exact pull_isInvertible _ (nativeFlat_invertible w₁ _) _
  apply (relativeMap_smooth hA hB hP hAi hBi).congr_of_eventuallyEq
  filter_upwards [(patch_open S p).mem_nhds (patch_center S p)] with q hq
  exact relative_coefficients S g w₀ w₁ hc hr p q hq

/-- Genuine native Hom-bundle smoothness supplies the original all-chart
SmoothAlong condition required by the checked Whitney first-jet theorem. -/
theorem relative_smoothAlong (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    SmoothAlongSubmanifold S (relative S g w₀ w₁ hc hr) :=
  Ch08RelativeNativeFirstJet.smoothAlong_of_homPoint S _
    (Ch08RelativeNativeFirstJet.homPoint_smooth_of_centered S _
      (relative_centered_smooth S g w₀ w₁ hc hr))

#print axioms metric_frame
#print axioms flat_frame
#print axioms tangent_frame
#print axioms relative_coefficients
#print axioms relative_centered_smooth
#print axioms relative_smoothAlong
end CannasHarness.Smooth.Ch08NativeCoisotropicSmooth

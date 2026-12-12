import CannasHarness.Chapter30ActualNativeNullHomotopyTransport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Algebra.Structures
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMaskedNativeFlowTrace
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,E×ℝ)
local notation "IQ" => ((IT).prod (IR))
local notation "N" => (M×ℝ)
local instance nativeTraceSpaceChart : ChartedSpace (E×ℝ) N := prodChartedSpace E M ℝ ℝ
local instance nativeTraceSpaceSmooth : IsManifold IT ∞ N := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ

def actualNativeMaskedFlowTime (χ : M→ℝ) (p : M) (s : ℝ) : ℝ :=
  χ p*Real.smoothTransition s

/-- Full spacetime trace equals the actual flow for variable
masked time. It is defined on the real ambient manifold itself,
not a supposedly forward-invariant restricted initial neighborhood. -/
def actualNativeMaskedFlowTrace (Φ : M×ℝ→M) (χ : M→ℝ) (q : N×ℝ) : N :=
  let t := actualNativeMaskedFlowTime χ q.1.1 q.2
  (Φ (q.1.1,t),t)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualNativeMaskedFlowTrace_smooth
    (Φ : M×ℝ→M) (hΦ : ContMDiff IP IE ∞ Φ) (χ : M→ℝ) (hχ : ContMDiff IE IR ∞ χ) :
    ContMDiff IQ IT ∞ (actualNativeMaskedFlowTrace Φ χ) := by
  let p : N×ℝ→M := fun q↦q.1.1
  let t : N×ℝ→ℝ := fun q↦actualNativeMaskedFlowTime χ (p q) q.2
  have hs : ContMDiff IT IE ∞ (Prod.fst : N→M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hp : ContMDiff IQ IE ∞ p := hs.comp contMDiff_fst
  have ht : ContMDiff IQ IR ∞ t :=
    (hχ.comp hp).mul (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd)
  have hf : ContMDiff IQ IE ∞ (fun q↦Φ (p q,t q)) := hΦ.comp (hp.prodMk ht)
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk ht

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual time jet of the masked native trace factors through
the genuine original spatial time jet, multiplied by the ordinary
derivative of the real masking time. -/
theorem actualNativeMaskedFlowTrace_time_jet
    (Φ : M×ℝ→M) (hΦ : ContMDiff IP IE ∞ Φ) (χ : M→ℝ) (hχ : ContMDiff IE IR ∞ χ)
    (q : N) (r : ℝ) :
    let a := actualNativeMaskedFlowTime χ q.1 r
    let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t : ℝ↦Φ (q.1,t)) a
    let d : ℝ→L[ℝ]ℝ := fderiv ℝ (actualNativeMaskedFlowTime χ q.1) r
    (show E×ℝ from mfderiv IQ IT (actualNativeMaskedFlowTrace Φ χ) (q,r) (0,1))=
      d 1 • (J 1,(1:ℝ)) := by
  dsimp only
  let τ := actualNativeMaskedFlowTime χ q.1
  let a := τ r
  let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t : ℝ↦Φ (q.1,t)) a
  let d : ℝ→L[ℝ]ℝ := fderiv ℝ τ r
  let A := actualNativeMaskedFlowTrace Φ χ
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul Real.smoothTransition.contDiff
  have hτD : HasMFDerivAt IR IR τ r d :=
    ((hτ.differentiable (by simp)).differentiableAt (x:=r)).hasFDerivAt.hasMFDerivAt
  have hTraj : ContMDiff IR IE ∞ (fun t : ℝ↦Φ (q.1,t)) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hD : HasMFDerivAt IR IE (fun t : ℝ↦Φ (q.1,t)) a J :=
    (hTraj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hA : HasMFDerivAt IR IT (fun s : ℝ↦A (q,s)) r ((J.comp d).prod d) := by
    rw [modelWithCornersSelf_prod]
    exact (hD.comp r hτD).prodMk hτD
  let left : ℝ→L[ℝ]((E×ℝ)×ℝ) := (0:ℝ→L[ℝ](E×ℝ)).prod (1:ℝ→L[ℝ]ℝ)
  have hL : HasMFDerivAt IR IQ (fun s : ℝ↦(q,s)) r left :=
    (hasMFDerivAt_const (I:=IR) (I':=IT) q r).prodMk ((hasFDerivAt_id (𝕜:=ℝ) r).hasMFDerivAt)
  let B : ((E×ℝ)×ℝ)→L[ℝ](E×ℝ) := mfderiv IQ IT A (q,r)
  have hDer : HasMFDerivAt IR IT (fun s : ℝ↦A (q,s)) r (B.comp left) :=
    ((actualNativeMaskedFlowTrace_smooth Φ hΦ χ hχ).mdifferentiableAt (by simp)).hasMFDerivAt.comp r hL
  have hEq : B.comp left=(J.comp d).prod d := hDer.mfderiv.symm.trans hA.mfderiv
  have hv : B (0,1)=(J (d 1),d 1) :=
    congrArg (fun Q : ℝ→L[ℝ](E×ℝ)↦Q 1) hEq
  have he : J (d 1)=d 1 • J 1 := by nth_rw 1 [←mul_one (d 1)]; exact map_smul J _ _
  change B (0,1)=d 1 • (J 1,(1:ℝ))
  rw [hv,he]
  exact Prod.ext rfl (by change d 1=d 1*1; rw [mul_one])

/-- Whole closed-form endpoint transport for the genuine masked trace.
The native vertical kernel condition is required only where initial
points lie in the original open working region and the true original
time lies in [0,1]; off this region the trace time derivative is zero. -/
theorem actualNativeMaskedFlowTrace_preserves_endpoints [FiniteDimensional ℝ E]
    (Φ : M×ℝ→M) (hΦ : ContMDiff IP IE ∞ Φ) (χ : M→ℝ) (hχ : ContMDiff IE IR ∞ χ)
    (V : Set M) (hχ0 : ∀ p∉V,χ p=0) (hχ1 : ∀ p,χ p∈Icc (0:ℝ) 1)
    (A : Form (E×ℝ) N 2) (hA : A.IsSmooth) (hAc : A.IsClosed)
    (hVert : ∀ p∈V,∀ t∈Icc (0:ℝ) 1,∀ w : E×ℝ,
      let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t' : ℝ↦Φ (p,t')) t
      Form.eval₂ A (Φ (p,t),t) (J 1,(1:ℝ)) w=0) :
    (Form.pullback (fun p : N↦actualNativeMaskedFlowTrace Φ χ (p,1)) A : Form (E×ℝ) N 2)=
      Form.pullback (fun p : N↦actualNativeMaskedFlowTrace Φ χ (p,0)) A := by
  let F := actualNativeMaskedFlowTrace Φ χ
  apply actual_native_closed_two_form_null_homotopy_transport F
      (actualNativeMaskedFlowTrace_smooth Φ hΦ χ hχ) A hA hAc
  intro q r w
  let τ := actualNativeMaskedFlowTime χ q.1
  let t := τ r
  let J : ℝ→L[ℝ]E := mfderiv IR IE (fun t' : ℝ↦Φ (q.1,t')) t
  let d : ℝ→L[ℝ]ℝ := fderiv ℝ τ r
  have hJet := actualNativeMaskedFlowTrace_time_jet Φ hΦ χ hχ q r
  let B : ((E×ℝ)×ℝ)→L[ℝ](E×ℝ) := mfderiv IQ IT F (q,r)
  change B (0,1)=d 1 • (J 1,(1:ℝ)) at hJet
  change Form.eval₂ A (Φ (q.1,t),t) (B (0,1)) w=0
  rw [hJet]
  by_cases hq : q.1∈V
  · have hκ := hχ1 q.1
    have ht : t∈Icc (0:ℝ) 1 := by
      constructor
      · exact mul_nonneg hκ.1 (Real.smoothTransition.nonneg _)
      · exact mul_le_one₀ hκ.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    let Q : (E×ℝ)[⋀^Fin 2]→L[ℝ]ℝ := A (Φ (q.1,t),t)
    have hw := hVert q.1 hq t ht w
    change Q.curryLeft (J 1,(1:ℝ)) ![w]=0 at hw
    change Q.curryLeft (d 1 • (J 1,(1:ℝ))) ![w]=0
    rw [map_smul,ContinuousAlternatingMap.smul_apply,hw,smul_zero]
  · have hzero : τ=0 := by funext s; simp [τ,actualNativeMaskedFlowTime,hχ0 q.1 hq]
    have hd : d=0 := by
      change fderiv ℝ τ r=0
      have h : fderiv ℝ (fun _ : ℝ↦(0:ℝ)) r=0 := by simp
      exact hzero.symm ▸ h
    let Q : (E×ℝ)[⋀^Fin 2]→L[ℝ]ℝ := A (Φ (q.1,t),t)
    change Q.curryLeft (d 1 • (J 1,(1:ℝ))) ![w]=0
    rw [hd,zero_apply,zero_smul,map_zero,ContinuousAlternatingMap.coe_zero]
    rfl

end CannasHarness.Chapter28ActualMaskedNativeFlowTrace

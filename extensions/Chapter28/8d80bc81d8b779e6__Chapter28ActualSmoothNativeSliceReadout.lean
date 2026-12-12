import CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import Mathlib.Analysis.Normed.Module.Alternating.Curry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualSmoothNativeSliceReadout
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A small representation adapter for actual native continuous
alternating evaluations on two specified slice tangent vectors. -/
def actualSliceAlternatingBilinReadout (A:S [⋀^Fin 2]→L[ℝ]ℝ) :
    LinearMap.BilinForm ℝ S :=
  let Q := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=S) (F:=ℝ) (0:Fin 1)).symm
  let B : S→L[ℝ]S→L[ℝ]ℝ := Q.toContinuousLinearEquiv.toContinuousLinearMap.comp A.curryLeft
  LinearMap.mk₂ ℝ (fun u v↦B u v) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

theorem actualSliceAlternatingBilinReadout_eval (A:S [⋀^Fin 2]→L[ℝ]ℝ) (u v:S) :
    actualSliceAlternatingBilinReadout A u v=A ![u,v] := by
  let Q := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=S) (F:=ℝ) (0:Fin 1)
  have h := congrArg (fun C:S [⋀^Fin 1]→L[ℝ]ℝ↦C ![v]) (Q.apply_symm_apply (A.curryLeft u))
  exact h

variable {L D B E M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "X" => L×(B×S)
local notation "V" => D×(B×S)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,B×S)
local notation "Iₛ" => 𝓘(ℝ,S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

/-- The actual alternating form is pulled back along the genuine
native slice embedding, with no auxiliary arbitrary form field. -/
def actualNativeSliceBilinearReadout
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (A:Form E M 2) (t:L) (b:B) (w:S) :
    LinearMap.BilinForm ℝ S :=
  actualSliceAlternatingBilinReadout
    (Form.pullback (E:=S) (fun s:S↦e (t,b,s)) A w)

theorem actualNativeSliceBilinearReadout_eval
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (A:Form E M 2)
    (t:L) (b:B) (w:S) (hw:(t,b,w)∈e.source) (u v:S) :
    actualNativeSliceBilinearReadout e A t b w u v=
      actualChartTensor e A (t,b,w) (0,0,u) (0,0,v) := by
  let j:S→X := actualMarkedNativeSliceInclusion t b
  let J : S→L[ℝ]V := actualMarkedNativeSliceInclusionJet (D:=D) (B:=B) (S:=S)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (j w)
  have hJ : HasMFDerivAt Iₛ Iₓ j w J := actualMarkedNativeSliceInclusion_hasMFDerivAt t b w
  have he : HasMFDerivAt Iₓ Iₘ (e:X→M) (j w) d :=
    ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hw)).mdifferentiableAt
      (by simp : (∞:ℕ∞ω)≠0)).hasMFDerivAt
  let f:S→M := (e:X→M) ∘ j
  have hd : (mfderiv Iₛ Iₘ f w : S→L[ℝ]E)=d.comp J := (he.comp w hJ).mfderiv
  change actualSliceAlternatingBilinReadout
    (show S [⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E:=S) f A w) u v=_
  rw [actualSliceAlternatingBilinReadout_eval]
  change A (e (j w)) (fun i↦(mfderiv Iₛ Iₘ f w : S→L[ℝ]E) (![u,v] i))=
    A (e (j w)) ![d (0,0,u),d (0,0,v)]
  rw [hd]
  apply congrArg (A (e (j w)))
  funext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ S] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual native slice bilinear evaluations are continuous
at the identity of the slice as a consequence of the literal
native smooth form and true partial chart. No extra continuity
of native raw tangent representatives is inserted. -/
theorem actualNativeSliceBilinearReadout_continuousAt
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (A:Form E M 2) (hA:A.IsSmooth)
    (t:L) (b:B) (h0:(t,b,0)∈e.source) (u v:S) :
    ContinuousAt (fun w:S↦actualNativeSliceBilinearReadout e A t b w u v) 0 := by
  let j : S→X := actualMarkedNativeSliceInclusion t b
  let f : S→M := (e:X→M) ∘ j
  let W : Set S := j ⁻¹' e.source
  have hb : ContDiff ℝ ∞ (fun w:S↦(b,w)) := contDiff_const.prodMk contDiff_id
  have hj : ContMDiff Iₛ Iₓ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk hb.contMDiff
  have hW : IsOpen W := e.open_source.preimage hj.continuous
  have hf : ContMDiffOn Iₛ Iₘ ∞ f W :=
    e.contMDiffOn_toFun.comp hj.contMDiffOn (fun _ hw↦hw)
  have hN := actual_local_pullback_contDiffAt A hA f hW hf (0:S) h0
  have hEval : Continuous (fun C:S [⋀^Fin 2]→L[ℝ]ℝ↦C ![u,v]) := continuous_eval_const _
  have he : (fun w:S↦actualNativeSliceBilinearReadout e A t b w u v)=
      (fun w:S↦(Form.pullback (E:=S) f A w) ![u,v]) :=
    funext (fun w↦actualSliceAlternatingBilinReadout_eval _ u v)
  rw [he]
  exact hEval.continuousAt.comp hN.continuousAt

variable {G Dg : Type} [NormedAddCommGroup Dg] [NormedSpace ℝ Dg]
  [Group G] [TopologicalSpace G] [ChartedSpace Dg G] [FiniteDimensional ℝ E]

/-- Native original model's signed slice normalization. The entire
center slice tensor is determined by the original moment map, pure
native generator jet and true local quadratic; its native continuity
and readout are now derived rather than supplied. -/
theorem actualNativeSmoothCenterSliceTensor_from_moment
    (ψ : SmoothAction Dg G E M) (η:SymplecticForm E M)
    (μ:M→Dg→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (t:L) (b:B) (h0:(t,b,0)∈e.source)
    (ξ:Dg) (R:S≃ₗ[ℝ]S) (c:ℝ) (Q:S→L[ℝ]S→L[ℝ]ℝ)
    (hRead : ∀w:S,(t,b,w)∈e.source→μ (e (t,b,w)) ξ=c+Q w w)
    (hGen : ∀w:S,(t,b,w)∈e.source→
      (mfderiv Iₓ Iₘ (e:X→M) (t,b,w) : V→L[ℝ]E) (0,0,R w)=ψ.fundamental ξ (e (t,b,w))) :
    ∀u v:S,actualChartTensor e η.form (t,b,0) (0,0,u) (0,0,v)=
      actualQuadraticSymmetricPair Q (R.symm u) v :=
  actualNativeOriginalSliceTensor_from_quadraticMoment ψ η μ hμ e t b h0 ξ R c Q hRead hGen
    (actualNativeSliceBilinearReadout e η.form t b)
    (actualNativeSliceBilinearReadout_eval e η.form t b)
    (actualNativeSliceBilinearReadout_continuousAt e η.form η.isSymplectic.1 t b h0)

end CannasHarness.Chapter28ActualSmoothNativeSliceReadout


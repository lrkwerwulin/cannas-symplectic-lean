import CannasHarness.Chapter28ActualMarkedHamiltonianPairing
import CannasHarness.Chapter28ActualSliceTensorFromRadialPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualSliceTensorFromRadialPairing

variable {D E Dg L M G B S : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Dg] [NormedSpace ℝ Dg]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [TopologicalSpace L] [ChartedSpace D L] [TopologicalSpace M] [ChartedSpace E M]
  [Group G] [TopologicalSpace G] [ChartedSpace Dg G]
local notation "V" => D×(B×S)
local notation "X" => L×(B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,B×S)
local notation "Iₛ" => 𝓘(ℝ,S)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dg)
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

def actualMarkedNativeSliceInclusion (t:L) (b:B) (w:S) : X := (t,b,w)

def actualMarkedNativeSliceInclusionJet : S→L[ℝ]V :=
  (0:S→L[ℝ]D).prod (ContinuousLinearMap.inr ℝ B S)

theorem actualMarkedNativeSliceInclusion_hasMFDerivAt (t:L) (b:B) (w:S) :
    HasMFDerivAt Iₛ Iₓ (actualMarkedNativeSliceInclusion t b) w (actualMarkedNativeSliceInclusionJet (D:=D) (B:=B) (S:=S)) := by
  have hb : HasFDerivAt (fun _ : S↦b) (0:S→L[ℝ]B) w := hasFDerivAt_const _ _
  have hF : HasFDerivAt (fun s:S↦(b,s)) (ContinuousLinearMap.inr ℝ B S) w :=
    hb.prodMk (hasFDerivAt_id w)
  have ht : HasMFDerivAt Iₛ Iₗ (fun _ : S↦t) w (0:S→L[ℝ]D) := hasMFDerivAt_const _ _
  rw [modelWithCornersSelf_prod]
  exact ht.prodMk hF.hasMFDerivAt

/-- The actual original fundamental vector along the marked native
slice is computed by a genuine differentiable original-group curve.
Only equality of the action and slice curves as real germs is
needed. The native derivative may be a nontrivial rotation. -/
theorem actualNativeSliceGenerator_of_curves
    (ψ : SmoothAction Dg G E M) (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (t:L) (b:B) (w v:S) (hw:(t,b,w)∈e.source)
    (ξ:Dg) (γ:ℝ→G) (hγ0:γ 0=1)
    (hγ:HasMFDerivAt Iᵣ Iɢ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ))
    (σ:ℝ→S) (hσ0:σ 0=w)
    (hσ:HasFDerivAt σ (ContinuousLinearMap.toSpanSingleton ℝ v) 0)
    (hEq : (fun r:ℝ↦e (t,b,σ r))=ᶠ[𝓝 0] (fun r:ℝ↦ψ.action (γ r) (e (t,b,w)))) :
    (mfderiv Iₓ Iₘ (e:X→M) (t,b,w) : V→L[ℝ]E) (0,0,v)=
      ψ.fundamental ξ (e (t,b,w)) := by
  let x:X := (t,b,w)
  let j:S→X := actualMarkedNativeSliceInclusion t b
  let J : S→L[ℝ]V := actualMarkedNativeSliceInclusionJet (D:=D) (B:=B) (S:=S)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x
  let a:G→M := fun g↦ψ.action g (e x)
  let A:Dg→L[ℝ]E := mfderiv Iɢ Iₘ a 1
  have he : HasMFDerivAt Iₓ Iₘ (e:X→M) x d :=
    ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hw)).mdifferentiableAt
      (by simp : (∞:ℕ∞ω)≠0)).hasMFDerivAt
  have hj : HasMFDerivAt Iₛ Iₓ j w J := actualMarkedNativeSliceInclusion_hasMFDerivAt t b w
  have hL : HasMFDerivAt Iₛ Iₘ ((e:X→M) ∘ j) (σ 0) (d.comp J) :=
    hσ0.symm ▸ he.comp w hj
  have hLP : HasMFDerivAt Iᵣ Iₘ (fun r:ℝ↦e (t,b,σ r)) 0
      ((d.comp J).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) :=
    hL.comp (0:ℝ) hσ.hasMFDerivAt
  have ha : ContMDiff Iɢ Iₘ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hA : HasMFDerivAt Iɢ Iₘ a (γ 0) A :=
    hγ0.symm ▸ (ha.mdifferentiableAt (x:=(1:G)) (by simp)).hasMFDerivAt
  have hRP : HasMFDerivAt Iᵣ Iₘ (fun r:ℝ↦ψ.action (γ r) (e x)) 0
      (A.comp (ContinuousLinearMap.toSpanSingleton ℝ ξ)) :=
    hA.comp (0:ℝ) hγ
  have hLP' := hLP.congr_of_eventuallyEq hEq.symm
  have heq := hLP'.mfderiv.symm.trans hRP.mfderiv
  have hev := congrArg (fun F:ℝ→L[ℝ]E↦F 1) heq
  change d (J ((1:ℝ)•v))=A ((1:ℝ)•ξ) at hev
  simp only [one_smul] at hev
  change d (J v)=A ξ
  exact hev

def actualQuadraticBilinear (Q:S→L[ℝ]S→L[ℝ]ℝ) : LinearMap.BilinForm ℝ S :=
  LinearMap.mk₂ ℝ (fun w v↦Q w v) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

def actualQuadraticSymmetricPair (Q:S→L[ℝ]S→L[ℝ]ℝ) : LinearMap.BilinForm ℝ S :=
  actualQuadraticBilinear Q+(actualQuadraticBilinear Q).flip

theorem actualQuadratic_hasFDerivAt (Q:S→L[ℝ]S→L[ℝ]ℝ) (w:S) :
    HasFDerivAt (fun v:S↦Q v v) (Q w+Q.flip w) w := by
  have h : HasFDerivAt (fun v:S↦Q v v) ((Q w).comp (ContinuousLinearMap.id ℝ S)+Q.flip w) w :=
    Q.hasFDerivAt.clm_apply (hasFDerivAt_id w)
  exact h.congr_fderiv (by rw [ContinuousLinearMap.comp_id])

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact signed center slice tensor from the native original
Hamiltonian equation, genuine normal chart, and actual linear
generator and quadratic readout. On the real open source, the
local identity comes from two true chart derivatives, not a
supplied radial tensor equality. Only fixed-tangent continuity of
the actual chart readout and the physical generator/calibration
conditions are additional to the original action and chart. -/
theorem actualNativeOriginalSliceTensor_from_quadraticMoment
    (ψ : SmoothAction Dg G E M) (η:SymplecticForm E M)
    (μ:M→Dg→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (t:L) (b:B) (h0:(t,b,0)∈e.source)
    (ξ:Dg) (R:S≃ₗ[ℝ]S) (c:ℝ) (Q:S→L[ℝ]S→L[ℝ]ℝ)
    (hRead : ∀w:S,(t,b,w)∈e.source→μ (e (t,b,w)) ξ=c+Q w w)
    (hGen : ∀w:S,(t,b,w)∈e.source→
      (mfderiv Iₓ Iₘ (e:X→M) (t,b,w) : V→L[ℝ]E) (0,0,R w)=ψ.fundamental ξ (e (t,b,w)))
    (Bf:S→LinearMap.BilinForm ℝ S)
    (hB:∀w:S,(t,b,w)∈e.source→∀u v:S,
      Bf w u v=actualChartTensor e η.form (t,b,w) (0,0,u) (0,0,v))
    (hCont:∀u v:S,ContinuousAt (fun w:S↦Bf w u v) 0) :
    ∀u v:S,actualChartTensor e η.form (t,b,0) (0,0,u) (0,0,v)=
      actualQuadraticSymmetricPair Q (R.symm u) v := by
  let j : S→X := actualMarkedNativeSliceInclusion t b
  let J : S→L[ℝ]V := actualMarkedNativeSliceInclusionJet (D:=D) (B:=B) (S:=S)
  let U : Set S := j ⁻¹' e.source
  have hj : Continuous j := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hU : IsOpen U := e.open_source.preimage hj
  let f : M→ℝ := fun q↦μ q ξ
  have hf : ContMDiff Iₘ Iᵣ ∞ f :=
    (ContinuousLinearMap.apply ℝ ℝ ξ).contDiff.contMDiff.comp hμ.smooth
  have hp (w:S) (hw:w∈U) (v:S) : Bf w (R w) v=actualQuadraticSymmetricPair Q w v := by
    let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (j w)
    let A : E→L[ℝ]ℝ := mfderiv Iₘ Iᵣ f (e (j w))
    let g : S→ℝ := fun s↦Q s s+c
    have hB' := hB w hw (R w) v
    change Bf w (R w) v=Form.eval₂ η.form (e (j w)) (d (0,0,R w)) (d (0,0,v)) at hB'
    have hJet : d (0,0,R w)=ψ.fundamental ξ (e (j w)) := hGen w hw
    have hA : HasMFDerivAt Iₘ Iᵣ f (e (j w)) A :=
      (hf.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0)).hasMFDerivAt
    have he : HasMFDerivAt Iₓ Iₘ (e:X→M) (j w) d :=
      ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hw)).mdifferentiableAt
        (by simp : (∞:ℕ∞ω)≠0)).hasMFDerivAt
    have hj' : HasMFDerivAt Iₛ Iₓ j w J := actualMarkedNativeSliceInclusion_hasMFDerivAt t b w
    have hCalc : HasMFDerivAt Iₛ Iᵣ (f ∘ (e:X→M) ∘ j) w ((A.comp d).comp J) :=
      (hA.comp (j w) he).comp w hj'
    have hQ : HasMFDerivAt Iₛ Iᵣ g w (Q w+Q.flip w) :=
      ((actualQuadratic_hasFDerivAt Q w).add_const c).hasMFDerivAt
    have hRel : f ∘ (e:X→M) ∘ j=ᶠ[𝓝 w]g := by
      filter_upwards [hU.mem_nhds hw] with s hs
      exact (hRead s hs).trans (add_comm _ _)
    have hQ' := hQ.congr_of_eventuallyEq hRel
    have hd := congrArg (fun T:S→L[ℝ]ℝ↦T v) (hCalc.mfderiv.symm.trans hQ'.mfderiv)
    change A (d (0,0,v))=actualQuadraticSymmetricPair Q w v at hd
    rw [hJet] at hB'
    exact hB'.trans ((hμ.hamiltonian ξ (e (j w)) (d (0,0,v))).symm.trans hd)
  intro u v
  exact (hB 0 h0 u v).symm.trans
    (actualSliceTensor_zero_of_radialPairing R U hU h0 Bf (actualQuadraticSymmetricPair Q) hCont hp u v)

end CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor


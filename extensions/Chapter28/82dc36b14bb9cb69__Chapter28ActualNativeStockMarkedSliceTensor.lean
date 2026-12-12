import CannasHarness.Chapter28ActualUniformMarkedPeriodRotation
import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
import CannasHarness.Chapter28ActualSmoothNativeSliceReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUniformMarkedPeriodRotation
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
open CannasHarness.Chapter28ActualSmoothNativeSliceReadout
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualBookPolarDerivative

variable {N K L M D E B S : Type} [Fintype N] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [TopologicalSpace L] [ChartedSpace D L] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "X" => L×(B×S)
local notation "V" => D×(B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance stockCharts : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

/-- The selected single actual stock line rotates every genuine
weight coordinate at the calibrated unit-period speed. The actual
native derivative of its fundamental vector is deduced from the
same original group, not a newly chosen angular field. -/
theorem actualNativeStockMarkedSliceGenerator
    (ψ : SmoothAction Dɢ G E M) (e : PartialDiffeomorph Iₓ Iₘ X M ∞)
    (t:L) (b:B)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→S→S) (Ψ:S≃L[ℝ](K→ℂ))
    (Γ:N→ℝ)
    (hPhase : ∀ (h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (hMark : ∀r:ℝ,(χ.symm (fun _ :K↦Circle.exp (2*Real.pi*r))).val=
      actualTorusPeriodization (r•Γ))
    (hAct : ∀ (h:H)(w:S),(t,b,w)∈e.source→
      e (t,b,ρ h w)=ψ.action h.val (e (t,b,w))) :
    ∀w:S,(t,b,w)∈e.source→
      (mfderiv Iₓ Iₘ (e:X→M) (t,b,w) : V→L[ℝ]E)
        (0,0,actualFramePeriodRotation Ψ w)=
      ψ.fundamental (actualStockPeriodExponentialJet Γ) (e (t,b,w)) := by
  intro w hw
  let γ : ℝ→G := fun r↦actualTorusPeriodization (r•Γ)
  let σ : ℝ→S := actualFramePeriodCurve Ψ w
  let ξ : Dɢ := actualStockPeriodExponentialJet Γ
  have hg0 : γ 0=1 := by
    change actualStockPeriodExp ((0:ℝ)•Γ)=1
    rw [zero_smul,actualStockPeriodExp_zero]
  have hg : HasMFDerivAt Iᵣ Iɢ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ) :=
    actualStockPeriodLine_hasMFDerivAt Γ
  have hs0 : σ 0=w := actualFramePeriodCurve_zero Ψ w
  have hs : HasFDerivAt σ (ContinuousLinearMap.toSpanSingleton ℝ (actualFramePeriodRotation Ψ w)) 0 :=
    actualFramePeriodCurve_hasFDerivAt Ψ w
  have hE : (fun r:ℝ↦e (t,b,σ r))=ᶠ[𝓝 0] (fun r:ℝ↦ψ.action (γ r) (e (t,b,w))) := by
    filter_upwards [] with r
    let Z : K→Circle := fun _↦Circle.exp (2*Real.pi*r)
    let h : H := χ.symm Z
    have hh : χ h=Z := χ.apply_symm_apply Z
    have hval : σ r=ρ h w := by
      apply Ψ.injective
      change Ψ (Ψ.symm (actualUniformPeriodCurve (Ψ w) r))=Ψ (ρ h w)
      rw [Ψ.apply_symm_apply]
      funext i
      rw [hPhase,hh]
      rfl
    rw [hval,hAct h w hw]
    exact congrArg (fun x:G↦ψ.action x (e (t,b,w))) (hMark r)
  exact actualNativeSliceGenerator_of_curves ψ e t b w (actualFramePeriodRotation Ψ w) hw ξ γ hg0 hg σ hs0 hs hE

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ S] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The signed original native center slice tensor is now derived
from the actually calibrated full marked stock stabilizer, genuine
local chart/action, exact quadratic momentum formula and original
moment equation, without an assumed native generator, tensor
continuity or slice equality. The derived normalization is on the
same original charts and not global classification. -/
theorem actualNativeStockMarkedCenterSliceTensor
    (ψ : SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (t:L) (b:B) (h0:(t,b,0)∈e.source)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→S→S) (Ψ:S≃L[ℝ](K→ℂ))
    (Γ:N→ℝ)
    (hPhase : ∀ (h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (hMark : ∀r:ℝ,(χ.symm (fun _ :K↦Circle.exp (2*Real.pi*r))).val=
      actualTorusPeriodization (r•Γ))
    (hAct : ∀ (h:H)(w:S),(t,b,w)∈e.source→e (t,b,ρ h w)=ψ.action h.val (e (t,b,w)))
    (c:ℝ) (Q:S→L[ℝ]S→L[ℝ]ℝ)
    (hRead : ∀w:S,(t,b,w)∈e.source→
      μ (e (t,b,w)) (actualStockPeriodExponentialJet Γ)=c+Q w w) :
    ∀u v:S,actualChartTensor e η.form (t,b,0) (0,0,u) (0,0,v)=
      actualQuadraticSymmetricPair Q ((actualFramePeriodRotation Ψ).symm u) v :=
  actualNativeSmoothCenterSliceTensor_from_moment ψ η μ hμ e t b h0 (actualStockPeriodExponentialJet Γ)
    (actualFramePeriodRotation Ψ).toLinearEquiv c Q hRead
    (actualNativeStockMarkedSliceGenerator ψ e t b H χ ρ Ψ Γ hPhase hMark hAct)

end CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor


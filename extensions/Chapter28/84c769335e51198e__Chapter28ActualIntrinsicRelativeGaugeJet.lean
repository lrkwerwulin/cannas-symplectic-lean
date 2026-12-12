import CannasHarness.Chapter28ActualCenteredRelativePhaseJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualCenteredRelativePhaseJet
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (K→Circle) M]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

/-- Literal action by the phase evaluated at the original moment. -/
def actualNativeRelativeGauge (μ : M→V) (a : V→T) (p : M) : M := a (μ p)•p


/-- The actual native derivative of the gauge on the original
manifold. The normalized within derivative on the marked base is
retained, including at collapsed orbits. -/
theorem actualNativeRelativeGauge_mfderiv
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ)
    (D U : Set V) (hU : IsOpen U) (hMD : ∀ p,μ p∈D)
    (a : V→T) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U))
    (p : M) (hp : μ p∈U) (u : E) :
    mfderiv Iᴹ Iᴹ (actualNativeRelativeGauge μ a) p u =
      mfderiv Iᴹ Iᴹ (fun y : M↦a (μ p)•y) p
        (actualStockPeriodGenerator (K:=K) (E:=E) p
          (actualMarkedPhaseLog D a (μ p) (mfderiv Iᴹ 𝓘(ℝ,V) μ p u))+u) := by
  letI := standardCircleProductChartedSpace K
  obtain ⟨W,hW,hpW,_hWU,τ,hτ0,_hτ,hRec,hDer⟩ :=
    exists_actualCenteredRelativePhaseJet D U hU a ha (μ p) ⟨hMD p,hp⟩
  let R := fun x : M↦(τ (μ x),x)
  let A := actualStockPeriodAction (K:=K) (M:=M)
  let B := A ∘ R
  let C := fun y : M↦a (μ p)•y
  have hR : R p=(0,p) := by simp [R,hτ0]
  have hB : B p=p := by
    change A (R p)=p
    rw [hR]
    exact actualStockPeriodAction_zero (K:=K) p
  let L : E→L[ℝ]V := actualMarkedPhaseLog D a (μ p) ∘L mfderiv Iᴹ 𝓘(ℝ,V) μ p
  have hρ : HasMFDerivAt Iᴹ 𝓘(ℝ,V) (fun x↦τ (μ x)) p L :=
    actualRelativePhaseAngle_moment_derivative μ hμ D W hW hMD p hpW τ _ (hDer (μ p) ⟨hMD p,hpW⟩)
  have hRDer : HasMFDerivAt Iᴹ (𝓘(ℝ,V).prod Iᴹ) R p (L.prod (ContinuousLinearMap.id ℝ E)) :=
    hρ.prodMk (hasMFDerivAt_id p)
  have hA := actualStockPeriodAction_native_smooth hAct
  have hAD : MDifferentiableAt (𝓘(ℝ,V).prod Iᴹ) Iᴹ A (0,p) :=
    (hA (0,p)).mdifferentiableAt (by simp)
  have hBdiff : MDifferentiableAt Iᴹ Iᴹ B p := MDifferentiableAt.comp_of_eq p hAD hRDer.mdifferentiableAt hR
  have hBD : mfderiv Iᴹ Iᴹ B p u=actualStockPeriodGenerator (K:=K) (E:=E) p (L u)+u := by
    have hE := mfderiv_comp_of_eq hAD hRDer.mdifferentiableAt hR
    change mfderiv Iᴹ Iᴹ B p = _ at hE
    rw [hE,hRDer.mfderiv,hR]
    exact actualStockPeriodAction_at_zero_jet hAct p (L u) u
  have hCD : MDifferentiableAt Iᴹ Iᴹ C p := by
    have hc : ContMDiff Iᴹ Iᴹ ∞ C := hAct.comp (contMDiff_const.prodMk contMDiff_id)
    exact (hc p).mdifferentiableAt (by simp)
  have hEq : actualNativeRelativeGauge μ a=ᶠ[𝓝 p] C ∘ B := by
    filter_upwards [(hW.preimage hμ.continuous).mem_nhds hpW] with y hy
    change a (μ y)•y=(a (μ p))•(actualStockPeriodExp (τ (μ y))•y)
    rw [hRec (μ y) ⟨hMD y,hy⟩,mul_smul]
  rw [hEq.mfderiv_eq,mfderiv_comp_of_eq hCD hBdiff hB,hB]
  change mfderiv Iᴹ Iᴹ C p (mfderiv Iᴹ Iᴹ B p u)=_
  rw [hBD]
  rfl
end CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet

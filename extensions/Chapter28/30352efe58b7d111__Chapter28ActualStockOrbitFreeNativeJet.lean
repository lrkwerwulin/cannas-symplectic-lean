import CannasHarness.Chapter28ActualNativeZeroVelocityGerm
import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.CodexAIGCSelectedStatements

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockOrbitFreeNativeJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeZeroVelocityGerm

variable {K E M:Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local instance originalStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- A native orbit velocity killed at the identity forces the
entire one-parameter orbit curve to have zero native velocity.
This differentiates the actual translated orbit identity instead
of assuming a supplied native trivialization or chosen flow. -/
theorem actualStockOrbitCurve_zeroVelocity
    (ψ:SmoothAction D T E M) (p:M) (u:D)
    (γ:ℝ→T) (h0:γ 0=1) (hAdd:∀s t:ℝ,γ (s+t)=γ s*γ t)
    (hγ:HasMFDerivAt Iʀ Iᵀ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ u))
    (hKer:(mfderiv Iᵀ Iₘ (fun g:T↦ψ.action g p) 1:D→L[ℝ]E) u=0)
    (t:ℝ) :
    HasMFDerivAt Iʀ Iₘ (fun s:ℝ↦ψ.action (γ s) p) t (0:ℝ→L[ℝ]E) := by
  let f : ℝ→M := fun s↦ψ.action (γ s) p
  let a : T→M := fun g↦ψ.action g p
  let L : D→L[ℝ]E := mfderiv Iᵀ Iₘ a 1
  have ha : ContMDiff Iᵀ Iₘ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hraw := ((ha (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0:ℝ) hγ
  have he : (mfderiv Iᵀ Iₘ a (γ 0):D→L[ℝ]E)=L := by rw [h0]
  have hf : HasMFDerivAt Iʀ Iₘ f 0 (0:ℝ→L[ℝ]E) :=
    hraw.congr_mfderiv (by
      change (mfderiv Iᵀ Iₘ a (γ 0):D→L[ℝ]E).comp (ContinuousLinearMap.toSpanSingleton ℝ u)=0
      rw [he]
      apply ContinuousLinearMap.ext
      intro s
      change L (s • u)=0
      rw [map_smul,show L u=0 from hKer,smul_zero])
  let τ : ℝ→ℝ := fun s↦s-t
  have hτ : HasMFDerivAt Iʀ Iʀ τ t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hEq0 : τ t=0 := sub_self t
  have hF0 : HasMFDerivAt Iʀ Iₘ f (τ t) (0:ℝ→L[ℝ]E) := hEq0.symm ▸ hf
  have hs : HasMFDerivAt Iʀ Iₘ (f ∘ τ) t (0:ℝ→L[ℝ]E) :=
    (hF0.comp t hτ).congr_mfderiv (by
      change (0:ℝ→L[ℝ]E).comp (ContinuousLinearMap.id ℝ ℝ)=0
      exact ContinuousLinearMap.zero_comp _)
  let A : M→M := ψ.action (γ t)
  have hA : ContMDiff Iₘ Iₘ ∞ A := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hs' := ((hA ((f ∘ τ) t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hs
  have h : HasMFDerivAt Iʀ Iₘ (A ∘ (f ∘ τ)) t (0:ℝ→L[ℝ]E) :=
    hs'.congr_mfderiv (by
      change (mfderiv Iₘ Iₘ A ((f ∘ τ) t):E→L[ℝ]E).comp (0:ℝ→L[ℝ]E)=0
      exact ContinuousLinearMap.comp_zero _)
  have hWrite : A ∘ (f ∘ τ)=f := by
    funext s
    change ψ.action (γ t) (ψ.action (γ (s-t)) p)=ψ.action (γ s) p
    rw [←ψ.mul,←hAdd,show t+(s-t)=s by ring]
  rwa [hWrite] at h

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual native orbital derivative cannot develop a kernel
on a free stock orbit. Realize its vector by the exact period-one
torus curve, use the zero-velocity germ in the original manifold,
and use the actual orbit injectivity to get zero initial velocity. -/
theorem actualFreeStockOrbitJet_injective
    (ψ:SmoothAction D T E M) (p:M) (hFree:Injective (fun g:T↦ψ.action g p)) :
    Injective (mfderiv Iᵀ Iₘ (fun g:T↦ψ.action g p) 1:D→L[ℝ]E) := by
  let L : D→L[ℝ]E := mfderiv Iᵀ Iₘ (fun g:T↦ψ.action g p) 1
  have hK (u:D) (hu:L u=0) : u=0 := by
    obtain ⟨γ,_hγ,h0,hAdd,hJet⟩ := actualStockPeriodExponential_realizes_every_velocity u
    let f : ℝ→M := fun s↦ψ.action (γ s) p
    have hF : ∀t:ℝ,HasMFDerivAt Iʀ Iₘ f t (0:ℝ→L[ℝ]E) :=
      actualStockOrbitCurve_zeroVelocity ψ p u γ h0 hAdd hJet hu
    have hNear := actualNativeCurve_zeroVelocity_eventually_constant f hF 0
    have hΓ : γ=ᶠ[𝓝 (0:ℝ)] fun _↦(1:T) := by
      filter_upwards [hNear] with t ht
      apply hFree
      change ψ.action (γ t) p=ψ.action 1 p
      change ψ.action (γ t) p=ψ.action (γ 0) p at ht
      rwa [h0] at ht
    have hZero : HasMFDerivAt Iʀ Iᵀ γ 0 (0:ℝ→L[ℝ]D) :=
      (hasMFDerivAt_const (I:=Iʀ) (I':=Iᵀ) (1:T) (0:ℝ)).congr_of_eventuallyEq hΓ
    have hEq : ContinuousLinearMap.toSpanSingleton ℝ u=(0:ℝ→L[ℝ]D) :=
      hJet.mfderiv.symm.trans hZero.mfderiv
    have hv := congrArg (fun P:ℝ→L[ℝ]D↦P 1) hEq
    change (1:ℝ)•u=0 at hv
    rwa [one_smul] at hv
  intro x y h
  change L x=L y at h
  apply sub_eq_zero.mp (hK (x-y) ?_)
  rw [map_sub,h,sub_self]

#print axioms actualStockOrbitCurve_zeroVelocity
#print axioms actualFreeStockOrbitJet_injective
end CannasHarness.Chapter28ActualStockOrbitFreeNativeJet

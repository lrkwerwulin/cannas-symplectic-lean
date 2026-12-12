import CannasHarness.Chapter28ActualOriginalResidualMomentJet
import CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
import CannasHarness.Chapter28ActualStockPeriodExponentialJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalResidualOrbitJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalResidualMomentJet
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "R" => (N→ℝ)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The actual orbit through p has a centered parametrization by its
native tangent subspace inside the same W^ω. A true right inverse
of the orbit derivative is used locally in the actual stock period
exponential. The projection is only a global extension; on the
neighborhood in use its argument already lies in W^ω. -/
theorem exists_actualOriginalResidualOrbitJet
    (ψ:SmoothAction Dɢ G E M) (p:M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ Ω μ) (W:Submodule ℝ E)
    (e:PartialDiffeomorph Iₘ Iₘ M E ∞) (he:e p=0)
    (hJet:(mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E)
    (V:Set M) (hV:IsOpen V) (hpV:p∈V) (hVs:V⊆e.source) :
    let O := actualCenterOrbitJet ψ p
    let U := O.toLinearMap.range
    let Z := Wᵒ[actualNativeOrbitBilinear Ω.form p]
    let U₀ := U.comap Z.subtype
    IsCompl W Z → U≤Z → (∀q∈V,μ q=μ p→e q∈Z) →
    ∃(g:U₀→G)(o:U₀→Z),
      g 0=1 ∧ o 0=0 ∧ ContDiffAt ℝ ∞ o 0 ∧ HasFDerivAt o U₀.subtypeL 0 ∧
      ∀ᶠ u in 𝓝 (0:U₀),ψ.action (g u) p∈V ∧ (o u).val=e (ψ.action (g u) p) := by
  let O := actualCenterOrbitJet ψ p
  let U := O.toLinearMap.range
  let Z := Wᵒ[actualNativeOrbitBilinear Ω.form p]
  let U₀ := U.comap Z.subtype
  dsimp only
  intro hWZ hUZ hNear
  change IsCompl W Z at hWZ
  change U≤Z at hUZ
  let J := actualStockPeriodExponentialJet (K:=N)
  let D : R→L[ℝ]E := O.comp J
  let D₁ : R→L[ℝ]Z := D.codRestrict Z (fun u↦hUZ ⟨J u,rfl⟩)
  let D₂ : R→L[ℝ]U₀ := D₁.codRestrict U₀ (fun u↦show D u∈U from ⟨J u,rfl⟩)
  have hSurj : D₂.range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro u
    obtain ⟨x,hx⟩ := (show u.val.val∈U from u.property)
    obtain ⟨v,hv⟩ := (actualStockPeriodExponentialJet_bijective (K:=N)).2 x
    refine ⟨v,Subtype.ext (Subtype.ext ?_)⟩
    change O (J v)=u.val.val
    rw [show J v=x from hv]
    exact hx
  obtain ⟨s,hs⟩ := D₂.exists_rightInverse_of_surjective hSurj
  let g : U₀→G := fun u↦actualStockPeriodExp (s u)
  let a : U₀→M := fun u↦ψ.action (g u) p
  let r : U₀→E := fun u↦e (a u)
  let P : E→L[ℝ]Z := (Z.projectionOnto W hWZ.symm).toContinuousLinearMap
  let o : U₀→Z := P ∘ r
  have hg0 : g 0=1 := by
    change actualStockPeriodExp (s 0)=1
    rw [map_zero,actualStockPeriodExp_zero]
  have ha0 : a 0=p := by
    change ψ.action (g 0) p=p
    rw [hg0,ψ.one]
  have ho0 : o 0=0 := by
    change P (e (a 0))=0
    rw [ha0,he,map_zero]
  have hGS : ContMDiff 𝓘(ℝ,U₀) Iɢ ∞ g :=
    actualStockPeriodExp_native_smooth.comp s.contMDiff
  let A : G→M := fun v↦ψ.action v p
  have hAS : ContMDiff Iɢ Iₘ ∞ A := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have haS : ContMDiff 𝓘(ℝ,U₀) Iₘ ∞ a := hAS.comp hGS
  have hp : p∈e.source := hVs hpV
  have hMd : e.toOpenPartialHomeomorph.MDifferentiable Iₘ Iₘ :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have heD : (mfderiv Iₘ Iₘ e p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
    have h := hMd.symm_comp_deriv hp
    change (mfderiv Iₘ Iₘ e.symm (e p):E→L[ℝ]E).comp (mfderiv Iₘ Iₘ e p)=
      ContinuousLinearMap.id ℝ E at h
    apply ContinuousLinearMap.ext
    intro x
    have hx := congrArg (fun f:E→L[ℝ]E↦f x) h
    change (mfderiv Iₘ Iₘ e.symm (e p):E→L[ℝ]E) ((mfderiv Iₘ Iₘ e p:E→L[ℝ]E) x)=x at hx
    rw [he,hJet] at hx
    exact hx
  have hES : ContMDiffAt Iₘ Iₘ ∞ e (a 0) := by
    rw [ha0]
    exact (e.contMDiffOn_toFun p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hE : HasMFDerivAt Iₘ Iₘ e (a 0) (ContinuousLinearMap.id ℝ E) := by
    have h : ContMDiffAt Iₘ Iₘ ∞ e p := ha0 ▸ hES
    rw [ha0,←heD]
    exact (h.mdifferentiableAt (by simp)).hasMFDerivAt
  have hRaw : ContDiffAt ℝ ∞ r 0 := (hES.comp 0 haS.contMDiffAt).contDiffAt
  have hoS : ContDiffAt ℝ ∞ o 0 := P.contDiff.contDiffAt.comp 0 hRaw
  have hA : HasMFDerivAt Iɢ Iₘ A (g 0) O := by
    rw [hg0]
    exact (hAS.mdifferentiableAt (by simp)).hasMFDerivAt
  have hJ : HasMFDerivAt 𝓘(ℝ,R) Iɢ (actualStockPeriodExp (K:=N)) (s (0:U₀)) J := by
    rw [map_zero]
    exact (actualStockPeriodExp_native_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hG : HasMFDerivAt 𝓘(ℝ,U₀) Iɢ g 0 (J.comp s) :=
    hJ.comp 0 s.hasFDerivAt.hasMFDerivAt
  have hD0 : HasFDerivAt r (D.comp s) 0 := by
    have h : HasFDerivAt r ((ContinuousLinearMap.id ℝ E).comp (O.comp (J.comp s))) 0 :=
      (hE.comp 0 (hA.comp 0 hG)).hasFDerivAt
    have heq : (ContinuousLinearMap.id ℝ E).comp (O.comp (J.comp s))=D.comp s := by
      apply ContinuousLinearMap.ext
      intro u
      rfl
    rwa [heq] at h
  have hD : HasFDerivAt o U₀.subtypeL 0 := by
    have h := P.hasFDerivAt.comp 0 hD0
    have hEq : P.comp (D.comp s)=U₀.subtypeL := by
      apply ContinuousLinearMap.ext
      intro u
      have h0 := congrArg (fun j:U₀→L[ℝ]U₀↦(j u).val.val) hs
      change D (s u)=u.val.val at h0
      change P (D (s u))=u.val
      rw [h0]
      exact Submodule.projectionOnto_apply_left hWZ.symm _
    rwa [hEq] at h
  refine ⟨g,o,hg0,ho0,hoS,hD,?_⟩
  have hAN : Tendsto a (𝓝 (0:U₀)) (𝓝 p) := by
    have h : Tendsto a (𝓝 (0:U₀)) (𝓝 (a 0)) := haS.continuous.continuousAt
    rwa [ha0] at h
  filter_upwards [hAN.eventually (hV.mem_nhds hpV)] with u hu
  refine ⟨hu,?_⟩
  have hh := hNear (a u) hu (actualNativeStockMoment_invariant ψ Ω μ hμ (g u) p)
  change (P (e (a u))).val=e (a u)
  have hp' : P (e (a u))=(⟨e (a u),hh⟩:Z) := by
    change Z.projectionOnto W hWZ.symm (e (a u))=(⟨e (a u),hh⟩:Z)
    exact Submodule.projectionOnto_apply_left hWZ.symm (⟨e (a u),hh⟩:Z)
  exact congrArg Subtype.val hp'

#print axioms exists_actualOriginalResidualOrbitJet
end CannasHarness.Chapter28ActualOriginalResidualOrbitJet

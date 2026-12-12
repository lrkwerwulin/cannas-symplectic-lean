import CannasHarness.Chapter28ActualNativeMarkedTripleTransition
import CannasHarness.Chapter28ActualStockGlobalAxisPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAxisPhaseCocycle
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockAxisPhaseDensity
open CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Diffeo" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] in
theorem actualStockSingleRotate_continuous (j:I) (g:Circle) :
    Continuous (actualStockSingleRotate (J:=J) j g) := by
  apply continuous_fst.prodMk
  apply (continuous_fst.comp continuous_snd).prodMk
  apply continuous_pi
  intro k
  exact continuous_const.mul ((continuous_apply k).comp (continuous_snd.comp continuous_snd))

/-- Equivariance under any true stock slot rotation forces the
normalized selected phase to be invariant under that rotation on
the entire actual overlap, including the collapsed selected slot. -/
theorem actualStockAxisPhase_invariant (δ:Diffeo) (i j:I) (g:Circle) (a:X→Complex)
    (ha:ActualStockAxisPhaseOn δ i δ.source a)
    (hRot:∀x∈δ.source,actualStockSingleRotate j g x∈δ.source ∧
      δ (actualStockSingleRotate j g x)=actualStockSingleRotate j g (δ x)) :
    EqOn (a∘actualStockSingleRotate j g) a δ.source := by
  let R := actualStockSingleRotate (J:=J) j g
  let k : Complex := actualStockSinglePhase j g i
  have hk : k≠0 := Circle.coe_ne_zero _
  have hR : MapsTo R δ.source δ.source := fun _ hx↦(hRot _ hx).1
  have hA : ContinuousOn (a∘R) δ.source :=
    ha.1.continuousOn.comp (actualStockSingleRotate_continuous j g).continuousOn hR
  refine actualStockAxisFactor_unique i δ.open_source (fun x:X↦(δ x).2.2 i) (a∘R) a hA
    ha.1.continuousOn ?_ (fun x hx↦(ha.2 x hx).2)
  intro x hx
  have hf := (ha.2 (R x) (hR hx)).2
  have hEval : (δ (R x)).2.2 i=k*(δ x).2.2 i := congrArg (fun z:X↦z.2.2 i) (hRot x hx).2
  change (δ (R x)).2.2 i=(k*x.2.2 i)*a (R x) at hf
  exact mul_left_cancel₀ hk (hEval.symm.trans (hf.trans (mul_assoc _ _ _)))

/-- The ordinary composition identity on the true open chart
domain implies a unit-phase cocycle there. At zero this uses
literal coordinate variation through nonzero points and native
continuity, not evaluation of a quotient at zero. -/
theorem actualStockAxisPhase_cocycle
    (t₀₁ t₁₂ t₀₂:Diffeo) (i:I) {U:Set X} (hU:IsOpen U)
    (h₀₁:U⊆t₀₁.source) (h₁₂:MapsTo t₀₁ U t₁₂.source) (h₀₂:U⊆t₀₂.source)
    (hComp:EqOn t₀₂ (t₁₂∘t₀₁) U)
    (a₀₁ a₁₂ a₀₂:X→Complex)
    (ha₀₁:ActualStockAxisPhaseOn t₀₁ i t₀₁.source a₀₁)
    (ha₁₂:ActualStockAxisPhaseOn t₁₂ i t₁₂.source a₁₂)
    (ha₀₂:ActualStockAxisPhaseOn t₀₂ i t₀₂.source a₀₂) :
    EqOn a₀₂ (fun x↦a₁₂ (t₀₁ x)*a₀₁ x) U := by
  let b := fun x:X↦a₁₂ (t₀₁ x)*a₀₁ x
  have hB : ContinuousOn b U :=
    (ha₁₂.1.continuousOn.comp (t₀₁.contMDiffOn_toFun.continuousOn.mono h₀₁) h₁₂).mul
      (ha₀₁.1.continuousOn.mono h₀₁)
  refine actualStockAxisFactor_unique i hU (fun x:X↦(t₀₂ x).2.2 i) a₀₂ b
    (ha₀₂.1.continuousOn.mono h₀₂) hB (fun x hx↦(ha₀₂.2 x (h₀₂ hx)).2) ?_
  intro x hx
  calc
    (t₀₂ x).2.2 i=(t₁₂ (t₀₁ x)).2.2 i := congrArg (fun z:X↦z.2.2 i) (hComp hx)
    _=(t₀₁ x).2.2 i*a₁₂ (t₀₁ x) := (ha₁₂.2 (t₀₁ x) (h₁₂ hx)).2
    _=x.2.2 i*b x := by rw [(ha₀₁.2 x (h₀₁ hx)).2]; rw [mul_assoc,mul_comm (a₀₁ x)]

omit [DecidableEq I] in
/-- A chart cocycle certificate retains the genuine domain, the map
composition itself, and the smooth unit phases on all three full
pairwise sources. -/
def ActualStockAxisTripleCocycleOn (t₀₁ t₁₂ t₀₂:Diffeo) (i:I) (U:Set X) : Prop :=
  IsOpen U ∧ U⊆t₀₁.source ∧ MapsTo t₀₁ U t₁₂.source ∧ U⊆t₀₂.source ∧
    EqOn t₀₂ (t₁₂∘t₀₁) U ∧ ∃a₀₁ a₁₂ a₀₂:X→Complex,
      ActualStockAxisPhaseOn t₀₁ i t₀₁.source a₀₁ ∧
      ActualStockAxisPhaseOn t₁₂ i t₁₂.source a₁₂ ∧
      ActualStockAxisPhaseOn t₀₂ i t₀₂.source a₀₂ ∧
      EqOn a₀₂ (fun x↦a₁₂ (t₀₁ x)*a₀₁ x) U

omit [DecidableEq I] in
theorem ActualStockAxisTripleCocycleOn.restrict
    {t₀₁ t₁₂ t₀₂:Diffeo} {i:I} {U V:Set X} (h:IsOpen V) (hSub:V⊆U)
    (hC:ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i U) :
    ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i V := by
  obtain ⟨_,h₀₁,h₁₂,h₀₂,hE,a,b,c,ha,hb,hc,hF⟩ := hC
  exact ⟨h,hSub.trans h₀₁,fun _ hx↦h₁₂ (hSub hx),hSub.trans h₀₂,hE.mono hSub,
    a,b,c,ha,hb,hc,hF.mono hSub⟩

/-- On the named intersection of all three genuine transition
windows, construct all three actual smooth phases, then obtain
their cocycle rather than postulating it. -/
theorem exists_actualStockAxisTriplePhases
    (t₀₁ t₁₂ t₀₂:Diffeo) (i:I)
    (hRot:∀t ∈ ({t₀₁,t₁₂,t₀₂}:Set Diffeo),∀x∈t.source,∀a:Circle,
      actualStockSingleRotate i a x∈t.source ∧
      t (actualStockSingleRotate i a x)=actualStockSingleRotate i a (t x))
    (hRad:∀t ∈ ({t₀₁,t₁₂,t₀₂}:Set Diffeo),∀x∈t.source,‖(t x).2.2 i‖=‖x.2.2 i‖)
    (hComp:EqOn t₀₂ (t₁₂∘t₀₁) (actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source)) :
    ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i
      (actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source) := by
  classical
  have h₀₁ : t₀₁∈({t₀₁,t₁₂,t₀₂}:Set Diffeo) := by simp
  have h₁₂ : t₁₂∈({t₀₁,t₁₂,t₀₂}:Set Diffeo) := by simp
  have h₀₂ : t₀₂∈({t₀₁,t₁₂,t₀₂}:Set Diffeo) := by simp
  obtain ⟨a₀₁,ha⟩ := exists_actualStockAxisPhase_onEntireSource t₀₁ i (hRot _ h₀₁) (hRad _ h₀₁)
  obtain ⟨a₁₂,hb⟩ := exists_actualStockAxisPhase_onEntireSource t₁₂ i (hRot _ h₁₂) (hRad _ h₁₂)
  obtain ⟨a₀₂,hc⟩ := exists_actualStockAxisPhase_onEntireSource t₀₂ i (hRot _ h₀₂) (hRad _ h₀₂)
  let U := actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source
  have hU : IsOpen U := (actualSuccessiveNativeOverlap_open t₀₁ t₁₂).inter t₀₂.open_source
  have h01 : U⊆t₀₁.source := fun _ hx↦hx.1.1
  have h12 : MapsTo t₀₁ U t₁₂.source := fun _ hx↦hx.1.2
  have h02 : U⊆t₀₂.source := inter_subset_right
  exact ⟨hU,h01,h12,h02,hComp,a₀₁,a₁₂,a₀₂,ha,hb,hc,
    actualStockAxisPhase_cocycle t₀₁ t₁₂ t₀₂ i hU h01 h12 h02 hComp a₀₁ a₁₂ a₀₂ ha hb hc⟩

#print axioms actualStockAxisPhase_invariant
#print axioms actualStockAxisPhase_cocycle
#print axioms exists_actualStockAxisTriplePhases
end CannasHarness.Chapter28ActualStockAxisPhaseCocycle

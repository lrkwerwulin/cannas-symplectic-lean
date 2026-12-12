import CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
import CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iᵃ" => 𝓘(ℝ,Vᵃ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N

/-- The *original* native action with a value-dependent genuine
period-one phase and one retained constant phase. -/
def actualNativeMomentDrivenPeriodShift
    (ψ:SmoothAction D G E M) (μ:M→V) (a:V→Vᵃ) (C:G) : M→M :=
  fun x↦ψ.action (C*actualStockPeriodExp (a (μ x))) x

def actualNativePhysicalGaugeMap
    (ψ:SmoothAction D G E M) (μ:M→V) (Q:Set V) (f:V→ℝ) (C:G) : M→M :=
  actualNativeMomentDrivenPeriodShift ψ μ (actualPhysicalGaugeAngle Q f) C

theorem actualNativeMomentDrivenPeriodShift_moment
    (ψ:SmoothAction D G E M) (μ:M→V) (a:V→Vᵃ) (C:G)
    (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x) (x:M) :
    μ (actualNativeMomentDrivenPeriodShift ψ μ a C x)=μ x :=
  hInv _ _

theorem actualNativeMomentDrivenPeriodShift_equivariant
    (ψ:SmoothAction D G E M) (μ:M→V) (a:V→Vᵃ) (C:G)
    (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x) (g:G) (x:M) :
    actualNativeMomentDrivenPeriodShift ψ μ a C (ψ.action g x)=
      ψ.action g (actualNativeMomentDrivenPeriodShift ψ μ a C x) := by
  change ψ.action (C*actualStockPeriodExp (a (μ (ψ.action g x)))) (ψ.action g x)=
    ψ.action g (ψ.action (C*actualStockPeriodExp (a (μ x))) x)
  rw [hInv g x,←ψ.mul,←ψ.mul,mul_comm g]

theorem actualNativeMomentDrivenPeriodShift_comp
    (ψ:SmoothAction D G E M) (μ:M→V) (a a':V→Vᵃ) (C C':G)
    (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x) (x:M) :
    actualNativeMomentDrivenPeriodShift ψ μ a' C' (actualNativeMomentDrivenPeriodShift ψ μ a C x)=
      actualNativeMomentDrivenPeriodShift ψ μ (fun v↦a' v+a v) (C'*C) x := by
  change ψ.action (C'*actualStockPeriodExp (a' (μ (actualNativeMomentDrivenPeriodShift ψ μ a C x))))
      (ψ.action (C*actualStockPeriodExp (a (μ x))) x)=
    ψ.action ((C'*C)*actualStockPeriodExp (a' (μ x)+a (μ x))) x
  rw [actualNativeMomentDrivenPeriodShift_moment ψ μ a C hInv x,←ψ.mul,actualStockPeriodExp_add]
  congr 1
  ac_rfl

theorem actualNativeMomentDrivenPeriodShift_contMDiffOn
    (ψ:SmoothAction D G E M) (μ:M→V) (a:V→Vᵃ) (C:G)
    (U:Set M) (Q:Set V) (hμ:ContMDiff Iₘ Iᵛ ∞ μ) (hUQ:MapsTo μ U Q) (ha:ContDiffOn ℝ ∞ a Q) :
    ContMDiffOn Iₘ Iₘ ∞ (actualNativeMomentDrivenPeriodShift ψ μ a C) U := by
  have haμ : ContMDiffOn Iₘ Iᵃ ∞ (a∘μ) U := ha.contMDiffOn.comp hμ.contMDiffOn hUQ
  have hg : ContMDiffOn Iₘ Iɢ ∞ (fun x↦actualStockPeriodExp (a (μ x))) U :=
    (actualStockPeriodExp_native_smooth (K:=N)).comp_contMDiffOn haμ
  have hp : ContMDiffOn Iₘ Iₘ ∞ (fun x↦ψ.action (actualStockPeriodExp (a (μ x))) x) U :=
    ψ.smooth.comp_contMDiffOn (hg.prodMk (contMDiff_id.contMDiffOn (s:=U)))
  have hC : ContMDiff Iₘ Iₘ ∞ (ψ.action C) := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have H := hC.comp_contMDiffOn hp
  have he : actualNativeMomentDrivenPeriodShift ψ μ a C=
      (ψ.action C)∘(fun x↦ψ.action (actualStockPeriodExp (a (μ x))) x) :=
    funext (fun x↦ψ.mul C (actualStockPeriodExp (a (μ x))) x)
  rwa [he]

/-- On the *given actual open invariant original set*, the
physical gradient defines a native diffeomorphism with its true
inverse: reverse the angle and the original constant phase.
There is no openness assumption on the physical corner itself. -/
def actualNativePhysicalGaugeDiffeomorph
    (ψ:SmoothAction D G E M) (μ:M→V) (Q:Set V) (f:V→ℝ) (C:G)
    (U:Set M) (hU:IsOpen U) (hG:∀g:G,∀x∈U,ψ.action g x∈U)
    (hμ:ContMDiff Iₘ Iᵛ ∞ μ) (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (hUQ:MapsTo μ U Q) (hUn:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) :
    PartialDiffeomorph Iₘ Iₘ M M ∞ := by
  let a := actualPhysicalGaugeAngle Q f
  have ha : ContDiffOn ℝ ∞ a Q := actualPhysicalGaugeAngle_contDiffOn Q f hUn hf
  refine
    { toPartialEquiv :=
        { toFun := actualNativeMomentDrivenPeriodShift ψ μ a C
          invFun := actualNativeMomentDrivenPeriodShift ψ μ (fun v↦ -a v) C⁻¹
          source := U
          target := U
          map_source' := by intro x hx; exact hG _ x hx
          map_target' := by intro x hx; exact hG _ x hx
          left_inv' := ?_
          right_inv' := ?_ }
      open_source := hU
      open_target := hU
      contMDiffOn_toFun := actualNativeMomentDrivenPeriodShift_contMDiffOn ψ μ a C U Q hμ hUQ ha
      contMDiffOn_invFun := actualNativeMomentDrivenPeriodShift_contMDiffOn ψ μ (fun v↦ -a v) C⁻¹ U Q hμ hUQ ha.neg }
  · intro x _
    rw [actualNativeMomentDrivenPeriodShift_comp ψ μ a (fun v↦ -a v) C C⁻¹ hInv x]
    change ψ.action ((C⁻¹*C)*actualStockPeriodExp (-a (μ x)+a (μ x))) x=x
    rw [inv_mul_cancel,neg_add_cancel,actualStockPeriodExp_zero,mul_one,ψ.one]
  · intro x _
    rw [actualNativeMomentDrivenPeriodShift_comp ψ μ (fun v↦ -a v) a C⁻¹ C hInv x]
    change ψ.action ((C*C⁻¹)*actualStockPeriodExp (a (μ x)+ -a (μ x))) x=x
    rw [mul_inv_cancel,add_neg_cancel,actualStockPeriodExp_zero,mul_one,ψ.one]

theorem actualNativePhysicalGaugeDiffeomorph_map
    (ψ:SmoothAction D G E M) (μ:M→V) (Q:Set V) (f:V→ℝ) (C:G)
    (U:Set M) (hU:IsOpen U) (hG:∀g:G,∀x∈U,ψ.action g x∈U)
    (hμ:ContMDiff Iₘ Iᵛ ∞ μ) (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (hUQ:MapsTo μ U Q) (hUn:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) :
    let b := actualNativePhysicalGaugeDiffeomorph ψ μ Q f C U hU hG hμ hInv hUQ hUn hf
    b.source=U ∧ b.target=U ∧ (b:M→M)=actualNativePhysicalGaugeMap ψ μ Q f C := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms actualNativeMomentDrivenPeriodShift_comp
#print axioms actualNativeMomentDrivenPeriodShift_equivariant
#print axioms actualNativePhysicalGaugeDiffeomorph
#print axioms actualNativePhysicalGaugeDiffeomorph_map
end CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

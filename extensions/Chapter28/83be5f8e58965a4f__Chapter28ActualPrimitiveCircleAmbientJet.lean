import CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Filter Module BigOperators
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {I J N : Type} [Fintype I] [Fintype N]

/-- Actual integer cocharacter in the original ambient stock torus.
The labels from the complementary part of the marked basis do not enter. -/
def actualMarkedAmbientCocharacter (C:Basis (I⊕J) ℤ (N→ℤ)) : (I→ℤ)→ₗ[ℤ](N→ℤ) :=
  (Pi.basisFun ℤ I).constr ℤ (fun i↦C (Sum.inl i))

theorem actualMarkedAmbient_period (C:Basis (I⊕J) ℤ (N→ℤ)) (x:I→ℝ) :
    actualMarkedActiveDiskMonomial C (actualTorusPeriodization x)=
      actualTorusPeriodization (actualIntegralCoordinateRealExtension (actualMarkedAmbientCocharacter C) x) := by
  funext n
  change (∏ i:I,(actualTorusPeriodization x i)^(C (Sum.inl i) n))=_
  rw [actualIntegralCoordinateRealExtension_period]
  simp only [actualMarkedAmbientCocharacter,Basis.constr_basis]

theorem actualMarkedAmbient_cocharacter_line (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) (t:ℝ) :
    actualMarkedActiveDiskMonomial C (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)=
      actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z)) t := by
  rw [actualOriginalStockCircleLine_periodization,actualOriginalStockCircleLine_periodization,
    actualMarkedAmbient_period,map_smul,actualIntegralCoordinateRealExtension_cast]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dᴛ" => CircleProductModel I
local notation "Dɢ" => CircleProductModel N
local notation "Iᴛ" => 𝓘(ℝ,Dᴛ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local instance markedAtlas : ChartedSpace Dᴛ T := standardCircleProductChartedSpace I
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Literal original infinitesimal moment direction of this marked
period curve, in the stock Lie atlas (including its period normalization). -/
def actualMarkedAmbientCircleVelocity (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) : Dɢ :=
  actualStockPeriodExponentialJet (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z))

/-- Operator derivative of the ACTUAL full tangent action along the
marked circle. The compact torus linearization supplies native operator
smoothness; this is not a supplied generator in a different model. -/
def actualMarkedCircleLinearization
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (z:I→ℤ) : E→L[ℝ]E :=
  deriv (fun t:ℝ↦actualStockOriginalTangentHom (actualOriginalMarkedActiveDiskAction ψ C) p
    (actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark)
    (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)) 0

theorem actualMarkedCircleLinearization_hasDerivAt
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (z:I→ℤ) (u:E) :
    HasDerivAt (fun t:ℝ↦
      (mfderiv Iₘ Iₘ (ψ.action (actualOriginalStockCircleLine
        (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z)) t)) p:E→L[ℝ]E) u)
      (actualMarkedCircleLinearization ψ p C χ hMark z u) 0 := by
  let ρ := actualStockOriginalTangentHom (actualOriginalMarkedActiveDiskAction ψ C) p
    (actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark)
  let f := fun t:ℝ↦ρ (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)
  have h : ContDiff ℝ ∞ f :=
    ((actualStockOriginalTangentHom_contMDiff (actualOriginalMarkedActiveDiskAction ψ C) p
      (actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark)).comp
      (actualOriginalStockCircleLine_smooth (realIntegerLatticePoint z))).contDiff
  have hD := ((h.differentiable (by simp)).differentiableAt (x:=(0:ℝ))).hasDerivAt
  let ev : (E→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E u
  have hE := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ) hD
  have hEq : (fun t:ℝ↦ev (f t))=fun t:ℝ↦
      (mfderiv Iₘ Iₘ (ψ.action (actualOriginalStockCircleLine
        (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z)) t)) p:E→L[ℝ]E) u := by
    funext t
    change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C
      (actualOriginalStockCircleLine (realIntegerLatticePoint z) t))) p:E→L[ℝ]E) u=_
    rw [actualMarkedAmbient_cocharacter_line]
  exact hEq ▸ hE

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Derivative of the original orbit curve at each actual point.
The same stock Lie vector is used in the ORIGINAL moment equation. -/
theorem actualMarkedAmbientCircleAction_hasJet
    (ψ:SmoothAction Dɢ G E M) (q:M) (C:Basis (I⊕J) ℤ (N→ℤ)) (z:I→ℤ) :
    HasMFDerivAt Iʀ Iₘ (fun t:ℝ↦ψ.action
      (actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z)) t) q) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualMarkedAmbientCircleVelocity C z) q)) := by
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z))
  let o := fun h:G↦ψ.action h q
  have ho : ContMDiff Iɢ Iₘ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h0 : g 0=1 := actualOriginalStockCircleLine_zero _
  have ho1 : HasMFDerivAt Iɢ Iₘ o (g 0) (mfderiv Iɢ Iₘ o 1) := by
    rw [h0]
    exact (ho.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh := ho1.comp (0:ℝ) (actualOriginalStockCircleLine_hasJet _)
  let L : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ o 1
  let v : Dɢ := actualMarkedAmbientCircleVelocity C z
  have hEq : L.comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
      ContinuousLinearMap.toSpanSingleton ℝ (L v) := by
    apply ContinuousLinearMap.ext
    intro t
    change L (t • v)=t • L v
    exact L.map_smul t v
  exact hh.congr_mfderiv hEq

#print axioms actualMarkedAmbient_cocharacter_line
#print axioms actualMarkedCircleLinearization_hasDerivAt
#print axioms actualMarkedAmbientCircleAction_hasJet
end CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

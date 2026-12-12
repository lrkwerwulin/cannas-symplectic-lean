import CannasHarness.Chapter28ActualStockLinearFrameDisk
import CannasHarness.Chapter27ActualIntegerTorusHom
import CannasHarness.Chapter28ActualStockAxisGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualStockLinearFrameDisk

variable {I J N Y E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "C" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dᴄ" => CircleProductModel I
local notation "Dɢ" => CircleProductModel N
local notation "F" => (Y×(I→ℂ))
local notation "Iᴄ" => 𝓘(ℝ,Dᴄ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iꜰ" => 𝓘(ℝ,F)
local instance activeStockAtlas : ChartedSpace Dᴄ C := standardCircleProductChartedSpace I
local instance originalStockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- The actual fixed stock stabilizer coordinates use the active
integer columns of the very same ambient mark. -/
def actualMarkedActiveDiskMonomial (B:Basis (I⊕J) ℤ (N→ℤ)) : C→*G :=
  integerTorusHom (fun n i↦B (Sum.inl i) n)

theorem actualMarkedActiveDiskMonomial_contMDiff (B:Basis (I⊕J) ℤ (N→ℤ)) :
    ContMDiff Iᴄ Iɢ ∞ (actualMarkedActiveDiskMonomial B) :=
  integerTorusHom_smooth _

/-- Restrict the actual original action along the active monomial.
No separate action or assumed restricted smoothness is used. -/
def actualOriginalMarkedActiveDiskAction (ψ:SmoothAction Dɢ G E M)
    (B:Basis (I⊕J) ℤ (N→ℤ)) : SmoothAction Dᴄ C E M where
  action c q := ψ.action (actualMarkedActiveDiskMonomial B c) q
  one q := by rw [map_one,ψ.one]
  mul a b q := by rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp
    (((actualMarkedActiveDiskMonomial_contMDiff B).comp contMDiff_fst).prodMk contMDiff_snd)

theorem actualOriginalMarkedActiveDiskAction_fixes
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*C)
    (hMark:∀c:C,(χ.symm c).val=actualMarkedActiveDiskMonomial B c) :
    ∀ c:C,(actualOriginalMarkedActiveDiskAction ψ B).action c p=p := by
  intro c
  change ψ.action (actualMarkedActiveDiskMonomial B c) p=p
  rw [←hMark]
  exact (χ.symm c).property

variable [CompleteSpace E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- For the original marked ambient stock action, a real linear
frame matching its actual native full-stabilizer derivative gives
the *nonlinear* original transverse disk with the same literal
stock rotation, original action values, and exact native jet L.
A marked linear frame itself (and the complementary angular range
required for an orbit tube) is still a separate linear problem. -/
theorem exists_actualOriginalMarkedStabilizerDisk_from_linearSlice
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*C)
    (hMark:∀c:C,(χ.symm c).val=actualMarkedActiveDiskMonomial B c)
    (L:F→L[ℝ]E) (hL:Injective L)
    (hInter:∀c:C,∀z:F,L (actualStockTransverseRotation Y c z)=
      (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B c)) p:E→L[ℝ]E) (L z)) :
    ∃(r:ℝ)(hr:0<r)(s:actualStockFrameOpenBall F r→M),
      ContMDiff Iꜰ Iₘ ∞ s ∧ Injective s ∧ s (actualStockFrameOpenBall_zero F r hr)=p ∧
      HasMFDerivAt Iꜰ Iₘ s (actualStockFrameOpenBall_zero F r hr) L ∧
      ∀(c:C)(x:actualStockFrameOpenBall F r),
        s (actualStockFrameOpenBall_rotate (actualStockTransverseRotation Y)
          (actualStockTransverseRotation_norm (Y:=Y)) r c x)=
          ψ.action (actualMarkedActiveDiskMonomial B c) (s x) := by
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ B
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p B χ hMark
  have h : ∀c:C,∀z:F,L (actualStockTransverseRotation Y c z)=
      actualStockOriginalTangentEquiv ψ₀ p hp c (L z) := by
    intro c z
    rw [actualStockOriginalTangentEquiv_apply]
    exact hInter c z
  exact exists_actualOriginalStockDisk_from_linearFrame ψ₀ p hp
    (actualStockTransverseRotation Y) (actualStockTransverseRotation_norm (Y:=Y)) L hL h

#print axioms actualMarkedActiveDiskMonomial_contMDiff
#print axioms actualOriginalMarkedActiveDiskAction_fixes
#print axioms exists_actualOriginalMarkedStabilizerDisk_from_linearSlice
end CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

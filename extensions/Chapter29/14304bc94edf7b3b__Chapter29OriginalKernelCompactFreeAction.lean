import CannasHarness.Chapter29OriginalKernelJointLevelAction
import CannasHarness.CodexAIGCReduction

/-! Actual original kernel compactness, EXACT original SmoothAction
and freeness, all derived from original inputs. No supplied compact,
free, tangent, slice or principal-bundle witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29ActualKernelLevelFree
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelJointLevelAction
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Only a definitional spelling of the SAME original subgroup. -/
abbrev OriginalNativeKernel (s : Finset I) :=
  (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)).ker

local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts

include hCompact hq hPrim hCharts in
/-- Actual ORIGINAL subgroup is compact in its unchanged subspace
topology, by the CONSTRUCTED continuous inverse from a standard torus. -/
theorem actualOriginalKernelCompactSpace : CompactSpace N0 := by
  have hc : IsCompact (Set.range (F0).symm) := isCompact_range (F0).symm.continuous
  rw [Set.range_eq_univ.mpr (F0).symm.surjective] at hc
  exact ⟨hc⟩

/-- Literal original diagonal action in the EXACT already constructed
kernel and zero-level atlases. Actual joint smoothness is a conclusion
of the previous native stage, not a supplied action hypothesis. -/
def actualOriginalKernelZeroSmoothAction :
    letI := CSN
    letI := (B0).chartedSpace
    SmoothAction HN N0 HZ Z := by
  letI := CSN
  letI := (B0).chartedSpace
  exact {
    action g z := actualKernelZeroRotation Gamma normal bounds S.indices g.val z
    one := actualKernelZeroRotation_one Gamma normal bounds S.indices
    mul g h z := actualKernelZeroRotation_mul Gamma normal bounds S.indices g.val h.val z
    smooth := actualOriginalKernelJointAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts }

/-- The underlying MulAction is EXACTLY the pre-existing original
SubMulAction on the literal zero-level subtype, including original
orbit relation and quotient topology. -/
theorem actualOriginalKernelZeroSmoothAction_toMulAction :
    letI := CSN
    letI := (B0).chartedSpace
    letI := (B0).isManifold
    (actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).toMulAction=
      actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices := rfl

/-- Freeness is internally DERIVED from the actual complete active
family and its original integral basis extension. A cardinal equality
between two actual full Gamma bases aligns the old exact provider;
no finiteness, differential injectivity or IsFree witness is input. -/
theorem actualOriginalKernelZeroSmoothAction_free :
    letI := CSN
    letI := (B0).chartedSpace
    (actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).IsFree := by
  let G0 := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  have hm : m=n := by
    have hZ : Module.finrank ℤ Gamma=m := by simpa using Module.finrank_eq_card_basis Z0
    have hG : Module.finrank ℤ Gamma=n := by simpa using Module.finrank_eq_card_basis G0.basis
    exact hZ.symm.trans hG
  have hChartsM : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin m) Gamma P p) := by
    simpa only [hm] using hCharts
  letI := CSN
  letI := (B0).chartedSpace
  intro z
  ext g
  change actualKernelZeroRotation Gamma normal bounds S.indices g.val z=z ↔ g=1
  constructor
  · intro hFix
    exact actual_kernel_moment_level_action_free Gamma normal bounds P S hCompact hPrim hChartsM Z0 z g hFix
  · rintro rfl
    exact actualKernelZeroRotation_one Gamma normal bounds S.indices z

end CannasHarness.Chapter29OriginalKernelCompactFreeAction

import CannasHarness.Chapter29NativeKernelGroupTransport
import CannasHarness.Chapter29NativePivotPhaseSmoothness
import CannasHarness.Chapter29OriginalKernelTorusCoordinates

/-! Genuine native atlas and LieGroup on the ORIGINAL monomial-kernel
subtype, via actual integral coordinates DERIVED from original data.
Its subspace topology is never replaced. Inclusion phases are proved
smooth by the actual signed-power inverse, not declared smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativeHomeomorphicAtlas
open CannasHarness.Chapter29NativeKernelGroupTransport
open CannasHarness.Chapter29NativePivotPhaseSmoothness
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Canonical finite-enumeration instance of an actual finite subtype;
not a new dimensional/nonemptiness hypothesis. -/
noncomputable instance actualOriginalKernelFreePhaseFintype :
    Fintype (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts) :=
  Fintype.ofFinite _

local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "H0" => CircleProductModel C0

/-- Actual native atlas on the ORIGINAL inherited-topology subgroup. -/
@[reducible]
def actualOriginalKernelChartedSpace :
    ChartedSpace H0 (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  nativeKernelGroupChartedSpace C0 F0

theorem actualOriginalKernelIsManifold :
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    IsManifold 𝓘(ℝ,H0) ∞ (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  nativeKernelGroupIsManifold C0 F0

/-- TRUE joint smooth group multiplication and inversion on the
original native kernel. No supplied LieGroup/group-chart witness. -/
theorem actualOriginalKernelLieGroup :
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    LieGroup 𝓘(ℝ,H0) ∞ (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  nativeKernelGroupLieGroup C0 F0

def actualOriginalKernelCoordinatesDiffeomorph :
    letI := standardCircleProductChartedSpace C0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₘ⟮𝓘(ℝ,H0),𝓘(ℝ,H0)⟯(C0→Circle) :=
  nativeKernelGroupDiffeomorph C0 F0

/-- Each ORIGINAL selected phase is smooth on the genuine kernel
atlas, proved from the actual signed inverse coordinate construction. -/
theorem actualOriginalKernel_phase_contMDiff (j : S.indices) :
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    ContMDiff 𝓘(ℝ,H0) (𝓡 1) ∞ (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦g.val j) := by
  letI := standardCircleProductChartedSpace C0
  letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  let G := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  let e := actualPivotIndexEquiv G.index
  let f := actualOriginalKernelCoordinatesDiffeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  have h := (nativePivotTorusFill_phase_contMDiff C0
    (actualSelectedNormalCoordinates Gamma normal G.basis S.indices) e j).comp f.contMDiff
  have he : (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦
      pivotTorusFill (actualSelectedNormalCoordinates Gamma normal G.basis S.indices) e (F0 g) j)=
        (fun g↦g.val j) := by
    funext g
    have hi := actualOriginalKernelTorusHomeomorph_inverse_value Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts (F0 g)
    calc
      _ = ((F0).symm (F0 g)).val j := (congrFun hi j).symm
      _ = g.val j := congrArg (fun x : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦x.val j) ((F0).symm_apply_apply g)
  change ContMDiff 𝓘(ℝ,H0) (𝓡 1) ∞
    (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦
      pivotTorusFill (actualSelectedNormalCoordinates Gamma normal G.basis S.indices) e (F0 g) j) at h
  rw [he] at h
  exact h

/-- Native smooth inclusion into the STOCK full coordinate torus,
with both its original product topology and standard Circle charts. -/
theorem actualOriginalKernel_inclusion_contMDiff :
    letI := standardCircleProductChartedSpace S.indices
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    ContMDiff 𝓘(ℝ,H0) 𝓘(ℝ,CircleProductModel S.indices) ∞
      (Subtype.val : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker→S.indices→Circle) := by
  letI := standardCircleProductChartedSpace S.indices
  letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  exact standardCircleProduct_contMDiff_of_coords S.indices _ _
    (actualOriginalKernel_phase_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts)

/-- Actual native smooth inclusion into original COMPLEX coordinates,
needed for the full joint diagonal action; no assumed group embedding. -/
theorem actualOriginalKernel_complex_inclusion_contMDiff :
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
    ContMDiff 𝓘(ℝ,H0) 𝓘(ℝ,S.indices→ℂ) ∞
      (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦fun j↦(g.val j : ℂ)) := by
  letI := standardCircleProductChartedSpace S.indices
  letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  exact (standardCircleProduct_complex_coe_contMDiff S.indices).comp
    (actualOriginalKernel_inclusion_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts)

end CannasHarness.Chapter29OriginalKernelLieGroup

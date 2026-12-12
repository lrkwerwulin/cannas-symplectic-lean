import CannasHarness.Chapter29OriginalLevelFixedModel
import CannasHarness.Chapter29PredicateLevelGlobalAtlas

/-! Actual native global manifold on the ORIGINAL literal algebraic
nu=0 subtype, with its inherited topology. Every local chart, fixed
model, and compatibility is constructed, not supplied as a witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

/-- This abbreviation is DEFINITIONALLY the pre-existing literal zero
subtype, not a type copy, generated topology or quotient. -/
abbrev ActualOriginalKernelZeroLevel :=
  {z : s→ℂ // actualRestrictedKernelMoment Gamma normal bounds s z=0}

/-- Generic native regular-level helper. The actual ORIGINAL entries
below DERIVE the stated regularity from the original period/polytope
inputs and never assume a manifold/atlas/implicit-function witness. -/
def actualKernelZeroManifoldOfRegularity
    (hR : ∀z : s→ℂ,actualRestrictedKernelMoment Gamma normal bounds s z=0→
      Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) :
    PredicateLevelManifold (p := fun z : s→ℂ ↦ actualRestrictedKernelMoment Gamma normal bounds s z=0)
      (H := ActualKernelLevelModel Gamma normal s) :=
  predicateLevelManifold (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (fun z ↦ smoothAmbientSubmersionChart _ _ z.val
      (actualKernelMoment_contDiff Gamma normal bounds s)
      (actualKernelMoment_hasFDerivAt Gamma normal bounds s z.val) (hR z.val z.property))
    (fun z ↦ actualKernelTangentFixedCoordinates Gamma normal s z.val (hR z.val z.property))

variable [FiniteDimensional ℝ D] {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Completed native global structure from ORIGINAL selected data.
Actual dnu regularity, ambient IFT charts and fixed coordinates are
all constructed internally. No point/nonempty-level assumption. -/
def actualOriginalKernelZeroManifold :
    PredicateLevelManifold (p := fun z : S.indices→ℂ ↦ actualRestrictedKernelMoment Gamma normal bounds S.indices z=0)
      (H := ActualKernelLevelModel Gamma normal S.indices) :=
  actualKernelZeroManifoldOfRegularity Gamma normal bounds S.indices (fun z hz ↦ by
    rw [← actualKernelMoment_fderiv]
    exact actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz)

/-- Installable actual native ChartedSpace for the SAME inherited
literal zero subtype, with one fixed finite real coordinate model. -/
@[reducible]
def actualOriginalKernelZeroChartedSpace :
    ChartedSpace (ActualKernelLevelModel Gamma normal S.indices)
      (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :=
  (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace

/-- Native IsManifold for that exact constructed atlas, not a typed
interface whose manifold witness must be given by a client. -/
theorem actualOriginalKernelZeroIsManifold :
    letI := actualOriginalKernelZeroChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    IsManifold 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞
      (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :=
  (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).isManifold

/-- Raw finite-H native global manifold: internally selected supports,
actual original regularity and fixed-model smooth atlas. Empty P/level
is permitted; zero/redundant original inequalities are not discarded
by a new nonemptiness or selected-primitivity assumption. -/
def actualRawFiniteHalfspaceKernelZeroManifold [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    PredicateLevelManifold (p := fun z : S0.indices→ℂ ↦ actualRestrictedKernelMoment Gamma normal bounds S0.indices z=0)
      (H := ActualKernelLevelModel Gamma normal S0.indices) := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
  exact actualKernelZeroManifoldOfRegularity Gamma normal bounds S0.indices (fun z hz ↦ by
    rw [← actualKernelMoment_fderiv]
    exact actual_raw_finite_halfspace_zero_regular Gamma normal Z0 R0 h0 bounds P hCompact hCharts hP hPrimitive z hz)

end CannasHarness.Chapter29OriginalKernelZeroManifold

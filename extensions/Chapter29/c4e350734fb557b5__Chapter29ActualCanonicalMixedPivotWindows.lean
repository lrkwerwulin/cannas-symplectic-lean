import CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
import CannasHarness.Chapter28ActualNativePatchWindow
import CannasHarness.Chapter28ActualCoordinateReindexWindows
import CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
import CannasHarness.Chapter28ActualUniformMixedOrbitWindow
import Mathlib.Geometry.Manifold.Diffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
open CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualCoordinateReindexWindows
open CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
variable {D I : Type 0} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "X0" => Fin n→ℂ
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "levWindow" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B
local notation "f" => actualBoundaryAmbientGaugeRead Gamma normal bounds P S B
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "Echart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "Aq" => (actualBoundaryPivotQuotientDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)

/-- Select literally the active pivot coordinates at the given
original covector, not an independently chosen collapsing pattern. -/
def actualCanonicalActivePivotIndices : Set (Fin n) :=
  {k | xi (normal (B.pivot.index k).val).val=bounds (B.pivot.index k).val}

local notation "A" => actualCanonicalActivePivotIndices Gamma normal bounds P S B
local notation "Kₐ" => ↥A
local notation "K𝒻" => ↥(Aᶜ : Set (Fin n))
local instance activePivotFiniteType : Fintype Kₐ := Fintype.ofFinite _
local instance freePivotFiniteType : Fintype K𝒻 := Fintype.ofFinite _
local notation "Cₘ" => ((Kₐ⊕K𝒻)→ℂ)
local notation "Sₘ" => StockMixedCell Kₐ K𝒻
local notation "Hₘ" => ((K𝒻→ℝ)×(Kₐ→ℂ))
local notation "Iₘ" => (𝓘(ℝ,CircleProductModel K𝒻).prod 𝓘(ℝ,Hₘ))
local instance freeStockAtlas : ChartedSpace (CircleProductModel K𝒻) (K𝒻→Circle) :=
  standardCircleProductChartedSpace K𝒻

def actualCanonicalPivotSplit : Kₐ ⊕ K𝒻 ≃ Fin n := by
  classical
  exact Equiv.Set.sumCompl A

local notation "splt" => actualCanonicalPivotSplit Gamma normal bounds P S B

def actualCanonicalMixedFreeBounds (j : K𝒻) : ℝ :=
  bounds (B.pivot.index j.val).val

def actualCanonicalMixedFreeCenter (j : K𝒻) : ℝ :=
  xi (normal (B.pivot.index j.val).val).val

local notation "bc" => actualCanonicalMixedFreeBounds Gamma normal bounds P S B
local notation "pc" => actualCanonicalMixedFreeCenter Gamma normal bounds P S B
local notation "L" => actualComplexCoordinateReindex (splt).symm
local notation "ReW" => actualLinearImageOpen L WC
local notation "OC" => bookMixedPolarComplexDomain (I:=Kₐ) (J:=K𝒻)
local notation "OS" => bookMixedPolarFreeDomain (I:=Kₐ) bc
local notation "ePolar" => bookMixedPolarDiffeomorph (I:=Kₐ) bc
def actualCanonicalReindexedPivotDiffeomorph :
    letI := CSQ
    Diffeomorph 𝓘(ℝ,HQ) 𝓘(ℝ,Cₘ) VQ ReW ∞ := by
  letI := CSQ
  exact (Aq).trans (actualLinearOpenDiffeomorph L WC)
local notation "pivotSplitQuotient" => actualCanonicalReindexedPivotDiffeomorph Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

/-- The canonical quotient window in its EXISTING original atlas,
restricting the actual complex pivot chart by strict positive free
radii. It does not exclude any collapsed zero coordinate. -/
def actualCanonicalMixedQuotientOpen : Opens Q0 := by
  letI := CSQ
  exact actualComplexPatchMixedDomain (I:=Kₐ) (J:=K𝒻) pivotSplitQuotient

/-- The actual matching mixed-model window, cut only by the existing
complex pivot carrier and the strict free radii. -/
def actualCanonicalMixedModelOpen : Opens Sₘ :=
  actualComplexPatchMixedModel (I:=Kₐ) (J:=K𝒻) bc ReW

local notation "UQₘ" => actualCanonicalMixedQuotientOpen Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "UMₘ" => actualCanonicalMixedModelOpen Gamma normal bounds Z0 R0 h0 P S B

/-- Actual mutually inverse native chart maps between these two
genuine opens of the existing reduced quotient and the same mixed
model, preserving the fixed inherited topologies and atlases. -/
def actualCanonicalMixedChart :
    letI := CSQ
    Diffeomorph Iₘ 𝓘(ℝ,HQ) UMₘ UQₘ ∞ := by
  letI := CSQ
  exact actualMixedPatchToComplexManifold (I:=Kₐ) (J:=K𝒻) pivotSplitQuotient bc

local notation "Eₘ" => actualCanonicalMixedChart Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

theorem actualCanonicalMixedChart_pivot_readout (x : UMₘ) :
    letI := CSQ
    (pivotSplitQuotient (Opens.inclusion (actualPatchWindow_le (IM:=𝓘(ℝ,HQ))
      (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC) (Eₘ x)):Cₘ)=
      actualBookMixedPolarWrite bc x.val := by
  letI := CSQ
  exact actualMixedPatch_complex_readout (I:=Kₐ) (J:=K𝒻) pivotSplitQuotient bc x

/-- The genuine mixed chart contains the ENTIRE original fiber over
its given moment value. Strictness of the free radii is actually
deduced; no extra choice of orbit representative occurs. -/
theorem actualCanonicalMixedQuotientOpen_contains_fiber (hxi : xi∈P) (z : Q0) (hz : muQ z=xi) :
    z∈UQₘ := by
  letI := CSQ
  let x : VQ := ⟨z,actualBoundaryQuotientWindow_contains_fiber Gamma normal bounds
    Z0 R0 h0 P S hCompact q hq hPrim hCharts B hxi z hz⟩
  have hh : (pivotSplitQuotient x:Cₘ)∈OC := by
    intro j hzero
    have e : (Aq x).val j.val=0 := hzero
    have h := actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B x j.val
    change muQ z (normal (B.pivot.index j.val).val).val=
      bounds (B.pivot.index j.val).val-Complex.normSq ((Aq x).val j.val)/2 at h
    rw [hz,e] at h
    simp only [Complex.normSq_zero,zero_div,sub_zero] at h
    exact j.property h
  exact (actualPatchWindow_mem_iff (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC x).mpr hh

omit [FiniteDimensional ℝ D] in
theorem actualCanonicalMixedFreeCenter_lt (hxi : xi∈P) (j : K𝒻) : pc j<bc j := by
  have ha := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦xi∈T) S.carrier).mp hxi
  exact lt_of_le_of_ne (ha _ (B.pivot.index j.val).property) j.property

omit [FiniteDimensional ℝ D] in
private theorem actualCanonicalMixedWrite_free_normSq (x : OS) (j : K𝒻) :
    Complex.normSq (actualBookMixedPolarWrite bc x.val (Sum.inr j))=
      2*(bc j-x.val.2.1 j) := by
  change Complex.normSq ((x.val.1 j:ℂ)*(Real.sqrt (2*(bc j-x.val.2.1 j)):ℂ))=_
  have hp : x.val.2.1 j<bc j := x.property j
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul,Complex.normSq_ofReal,←pow_two,
    Real.sq_sqrt (by linarith)]

/-- All free circle angles at the reference moment and zero slice
belong to the actual mixed chart, not just to some chosen branch. -/
theorem actualCanonicalMixedModelOpen_contains_full_center (hxi : xi∈P) (t : K𝒻→Circle) :
    (t,pc,(0:Kₐ→ℂ))∈UMₘ := by
  let x : OS := ⟨(t,pc,0),actualCanonicalMixedFreeCenter_lt Gamma normal bounds P S B hxi⟩
  let w : X0 := (L).symm (actualBookMixedPolarWrite bc x.val)
  have hNorm (k : Fin n) : Complex.normSq (w k)=
      2*(bounds (B.pivot.index k).val-xi (normal (B.pivot.index k).val).val) := by
    obtain ⟨j,rfl⟩ := (splt).surjective k
    have hj : w ((splt) j)=actualBookMixedPolarWrite bc x.val j := by
      change (L).symm (actualBookMixedPolarWrite bc x.val) ((splt) j)=_
      rw [actualComplexCoordinateReindex_inverse_value,Equiv.symm_apply_apply]
    rw [hj]
    cases j with
    | inl i =>
      have hi : xi (normal (B.pivot.index i.val).val).val=bounds (B.pivot.index i.val).val := i.property
      change Complex.normSq (0:ℂ)=2*(bounds (B.pivot.index i.val).val-
        xi (normal (B.pivot.index i.val).val).val)
      rw [hi,Complex.normSq_zero,sub_self,mul_zero]
    | inr j =>
      exact actualCanonicalMixedWrite_free_normSq Gamma normal bounds P S B x j
  have hm := actualBoundaryPivotMoment_eq_of_pivot_norms Gamma normal bounds Z0 R0 h0 P S B w xi hNorm
  have hw : w∈WC := by
    change ∀i : ActualBoundaryNonpivot Gamma normal bounds P S B,
      actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B w
        (normal i.val.val).val<bounds i.val.val
    rw [hm]
    exact actualBoundaryNonpivot_strict Gamma normal bounds P S B hxi
  exact (actualPatchWindow_mem_iff (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW x).mpr hw

/-- There is one single uniform full-angle product window in the
ACTUAL canonical mixed chart around the literal original moment. -/
theorem actualCanonicalMixedChart_has_uniform_window (hxi : xi∈P) :
    ∃ U : Set (K𝒻→ℝ),IsOpen U ∧ pc∈U ∧ ∃r : ℝ,0<r ∧ actualMixedSeamWindow (I:=Kₐ) U r⊆UMₘ :=
  exists_actualUniformMixedOrbitWindow (I:=Kₐ) (J:=K𝒻) ((UMₘ):Set Sₘ) (UMₘ).isOpen pc
    (actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi)

theorem actualCanonicalMixedChart_free_moment (x : UMₘ) (j : K𝒻) :
    letI := CSQ
    muQ (Eₘ x).val (normal (B.pivot.index j.val).val).val=x.val.2.1 j := by
  letI := CSQ
  let y : VQ := Opens.inclusion (actualPatchWindow_le (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC) (Eₘ x)
  have he := congrFun (actualCanonicalMixedChart_pivot_readout Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B x) (Sum.inr j)
  change (Aq y).val j.val=actualBookMixedPolarWrite bc x.val (Sum.inr j) at he
  have h := actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B y j.val
  change muQ (Eₘ x).val (normal (B.pivot.index j.val).val).val=
    bc j-Complex.normSq ((Aq y).val j.val)/2 at h
  let u : OS := Opens.inclusion (actualPatchWindow_le (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW) x
  have hN := actualCanonicalMixedWrite_free_normSq Gamma normal bounds P S B u j
  change Complex.normSq (actualBookMixedPolarWrite bc x.val (Sum.inr j))=2*(bc j-x.val.2.1 j) at hN
  rw [he,hN] at h
  linarith

theorem actualCanonicalMixedChart_active_moment (x : UMₘ) (i : Kₐ) :
    letI := CSQ
    muQ (Eₘ x).val (normal (B.pivot.index i.val).val).val=
      bounds (B.pivot.index i.val).val-Complex.normSq (x.val.2.2 i)/2 := by
  letI := CSQ
  let y : VQ := Opens.inclusion (actualPatchWindow_le (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC) (Eₘ x)
  have he := congrFun (actualCanonicalMixedChart_pivot_readout Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B x) (Sum.inl i)
  change (Aq y).val i.val=x.val.2.2 i at he
  have h := actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B y i.val
  change muQ (Eₘ x).val (normal (B.pivot.index i.val).val).val=
    bounds (B.pivot.index i.val).val-Complex.normSq ((Aq y).val i.val)/2 at h
  rwa [he] at h

end CannasHarness.Chapter29ActualCanonicalMixedPivotWindows

import CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
import CannasHarness.Chapter29OriginalResidualMoment
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "OrigN" => (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "move" => actualBoundaryLevelWindowRotate Gamma normal bounds Z0 P S B
local notation "gg" => actualBoundaryPositiveGauge Gamma normal bounds Z0 P S B
local notation "normZ" => actualBoundaryNormalizedLevelPoint Gamma normal bounds Z0 P S B
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "readW" => actualBoundaryPivotGaugeRead Gamma normal bounds Z0 R0 h0 P S B
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The actual quotient window expressed by strict NONPIVOT values of
the SAME original moment. It is saturated,not a different quotient. -/
def actualBoundaryQuotientWindow : Set Q0 := {b | ∀i : NN,muQ b (normal i.val.val).val<bounds i.val.val}
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

theorem actualBoundaryQuotientWindow_open : IsOpen V := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have hm := (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).continuous
  have he : V=⋂i : NN,{b : Q0 | muQ b (normal i.val.val).val<bounds i.val.val} := by
    ext b
    simp [actualBoundaryQuotientWindow]
  rw [he]
  exact isOpen_iInter_of_finite (fun i↦isOpen_lt
    ((ContinuousLinearMap.apply ℝ ℝ (normal i.val.val).val).continuous.comp hm) continuous_const)

theorem actualBoundaryQuotientWindow_preimage_mem (z : Z) : pi0 z∈V↔z∈U := by
  have h := actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  constructor
  · intro hz i h0i
    have hi := hz i
    have hh := h i.val
    rw [h0i,Complex.normSq_zero] at hh
    change actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
      z.val (normal i.val.val).val<bounds i.val.val at hi
    linarith
  · intro hz i
    have hs : 0<Complex.normSq (z.val i.val) := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz i))
    have hh := h i.val
    change actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
      z.val (normal i.val.val).val<bounds i.val.val
    linarith

local notation "L" => (pi0 ⁻¹' V)
local notation "pr" => ((V).restrictPreimage pi0)

theorem actualBoundaryQuotientProjection_isQuotientMap : IsQuotientMap pr :=
  (isQuotientMap_quotient_mk' : IsQuotientMap pi0).restrictPreimage_isOpen
    (actualBoundaryQuotientWindow_open Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)

def actualBoundaryLevelWindowFromPreimage (z : L) : U :=
  ⟨z.val,(actualBoundaryQuotientWindow_preimage_mem Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B z.val).mp z.property⟩
local notation "toU" => actualBoundaryLevelWindowFromPreimage Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

/-- The actual gauge readout descends to the SAME quotient-open set.
Choosing a lift is used only in the definition;the exact all-orbit
independence is shown below. -/
def actualBoundaryQuotientRead (b : V) : W :=
  readW (toU ((actualBoundaryQuotientProjection_isQuotientMap Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B).surjective b).choose)
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

theorem actualBoundaryQuotientRead_projection (z : L) : readQ (pr z)=readW (toU z) := by
  let hy := (actualBoundaryQuotientProjection_isQuotientMap Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B).surjective (pr z)
  let y : L := hy.choose
  have he : pi0 y.val=pi0 z.val := congrArg Subtype.val hy.choose_spec
  obtain ⟨g,hg⟩ := Quotient.exact he
  have hg' : toU y=move g (toU z) := Subtype.ext hg.symm
  change readW (toU y)=readW (toU z)
  rw [hg']
  exact actualBoundaryPivotGaugeRead_orbit_invariant Gamma normal bounds Z0 R0 h0 P S B g (toU z)

theorem actualBoundaryQuotientRead_continuous : Continuous readQ := by
  apply (actualBoundaryQuotientProjection_isQuotientMap Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B).continuous_iff.mpr
  have hfun : readQ∘pr=readW∘toU := funext
    (actualBoundaryQuotientRead_projection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)
  rw [hfun]
  exact (actualBoundaryPivotGaugeRead_continuous Gamma normal bounds Z0 R0 h0 P S B).comp
    (continuous_subtype_val.subtype_mk _)

/-- Literal inverse into the same quotient through the ACTUAL
positive-real gauge section of the original moment zero level. -/
def actualBoundaryQuotientSection (w : W) : V :=
  ⟨pi0 (secZ w),(actualBoundaryQuotientWindow_preimage_mem Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B (secZ w)).mpr
      (actualBoundaryPivotZeroSection_mem_levelWindow Gamma normal bounds Z0 R0 h0 P S B w)⟩
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

theorem actualBoundaryQuotientSection_continuous : Continuous secQ :=
  ((continuous_quotient_mk' : Continuous pi0).comp
    (actualBoundaryPivotZeroSection_continuous Gamma normal bounds Z0 R0 h0 P S B)).subtype_mk _

theorem actualBoundaryQuotientRead_section (w : W) : readQ (secQ w)=w := by
  let z : L := ⟨secZ w,(secQ w).property⟩
  change readQ (pr z)=w
  rw [actualBoundaryQuotientRead_projection]
  exact actualBoundaryPivotGaugeRead_section Gamma normal bounds Z0 R0 h0 P S B w

theorem actualBoundaryQuotientSection_read (b : V) : secQ (readQ b)=b := by
  obtain ⟨z,rfl⟩ := (actualBoundaryQuotientProjection_isQuotientMap Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B).surjective b
  apply Subtype.ext
  change pi0 (secZ (readQ (pr z)))=pi0 z.val
  rw [actualBoundaryQuotientRead_projection,actualBoundaryPivotZeroSection_gaugeRead]
  exact Quotient.sound ⟨gg (toU z),rfl⟩

/-- A real local chart of the ORIGINAL quotient near all points over
the base value of this pivot family,to an actual open set of C^n.
Both maps and inherited topologies are the genuine constructed ones. -/
def actualBoundaryPivotQuotientHomeomorph : V≃ₜW :=
  ⟨⟨readQ,secQ,
    actualBoundaryQuotientSection_read Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B,
    actualBoundaryQuotientRead_section Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B⟩,
    actualBoundaryQuotientRead_continuous Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B,
    actualBoundaryQuotientSection_continuous Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B⟩

/-- The actual moment in this true complex chart has the EXACT
signed quadratic pivot-coordinate equations,including at zero. -/
theorem actualBoundaryQuotientSection_moment (w : W) : muQ (secQ w).val=M w.val := by
  change actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (secZ w).val=M w.val
  exact actualResidualAmbientMoment_eq_of_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (secZ w).val (M w.val) (actualBoundaryPivotFill_norms Gamma normal bounds Z0 R0 h0 P S B w.val w.property)

theorem actualBoundaryPivotQuotientHomeomorph_moment (b : V) (k : Fin n) :
    muQ b.val (normal (B.pivot.index k).val).val=
      bounds (B.pivot.index k).val-Complex.normSq
        ((actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B b).val k)/2 := by
  have hl : muQ (secQ (readQ b)).val=muQ b.val := congrArg (fun y : V↦muQ y.val)
    (actualBoundaryQuotientSection_read Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B b)
  rw [actualBoundaryQuotientSection_moment] at hl
  rw [←hl]
  exact actualBoundaryPivotMoment_normal Gamma normal bounds Z0 R0 h0 P S B (readQ b).val k

/-- Every original point over the original pivot base really lies in
this chart;its nonpivot constraints are all strict by full coverage. -/
theorem actualBoundaryQuotientWindow_contains_fiber (hxi : xi∈P) (b : Q0) (hb : muQ b=xi) : b∈V := by
  intro i
  rw [hb]
  exact actualBoundaryNonpivot_strict Gamma normal bounds P S B hxi i
end CannasHarness.Chapter29ActualBoundaryPivotQuotientChart

import CannasHarness.Chapter29ActualFacetAuthorQuotientProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorQuotientSmoothSections
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
open CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow
open CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "QW" => facetAuthorQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "Hk" => (facetPhaseNormal A).ker
local notation "Mark" => FacetQuotientVertexMark A
local notation "WC" => facetAuthorQuotientFixedChart A
local notation "R" => facetQuotientComplexCoordinates A
local notation "πw" => facetAuthorOrbitProjection A
local notation "IL" => 𝓘(ℝ,facetZeroModel A)
local notation "IQ" => 𝓘(ℝ,K → ℂ)
local notation "J(" m ")" => (facetPhysicalActive A (m).vertex → ℂ)
local notation "IR(" m ")" => 𝓘(ℝ,J(m))
local notation "WW(" m ")" => ↥(facetAuthorVertexLevelWindow A (m).vertex)
local notation "SW(" m ")" => facetAuthorVertexPositiveSection A (m).vertex (m).isVertex (m).dual
local notation "GW(" m ")" => facetAuthorVertexWindowGauge A (m).vertex (m).dual
local notation "CW(" m ")" => facetAuthorVertexWindowCut A (m).vertex (m).dual (m).isVertex
local notation "NW(" m ")" => facetAuthorVertexWindowNormalize A (m).vertex (m).dual
local notation "CA(" m ")" => facetAuthorVertexActiveDilation A (m).vertex
local notation "BH(" m ")" => facetAuthorVertexBaseHomeomorph A (m).vertex (m).isVertex (m).dual

def facetAuthorQuotientChartOpens (m : Mark) : Opens QW :=
  ⟨(WC m).source,(WC m).open_source⟩

def facetAuthorQuotientRadialOpens (m : Mark) : Opens J(m) :=
  ⟨facetAuthorVertexRadialBase A m.vertex m.isVertex m.dual,
    facetAuthorVertexRadialBase_isOpen A m.vertex m.isVertex m.dual⟩

local notation "OW(" m ")" => facetAuthorQuotientChartOpens A m
local notation "BW(" m ")" => facetAuthorQuotientRadialOpens A m
local notation "BZ(" m ")" => facetVertexRadialOpens A (m).vertex (m).isVertex (m).dual
local notation "SZ(" m ")" => facetVertexPositiveSection A (m).vertex (m).isVertex (m).dual

def facetAuthorQuotientProjectedWindowPoint (m : Mark) (w : WW(m)) : OW(m) :=
  ⟨πw w.val,by
    change πw w.val ∈ (WC m).source
    rw [facetAuthorQuotientFixedChart_source]
    exact ⟨w.val,w.property,rfl⟩⟩

/-- Genuine author's active parameters, not the supported normalized
chart parameters silently used as its section. -/
def facetAuthorQuotientRadialCoordinate (m : Mark) (q : OW(m)) : BW(m) :=
  ⟨(R m).symm (WC m q.val),
    (Set.ext_iff.mp (facetAuthorQuotientFixedChart_target A m) (WC m q.val)).mp
      ((WC m).map_source q.property)⟩

local notation "Pwin(" m ")" => facetAuthorQuotientProjectedWindowPoint A m
local notation "Rad(" m ")" => facetAuthorQuotientRadialCoordinate A m

theorem facetAuthorQuotientRadialCoordinate_project (m : Mark) (w : WW(m)) :
    Rad(m) (Pwin(m) w) = CW(m) w := by
  apply Subtype.ext
  change (R m).symm (WC m (πw w.val)) = (CW(m) w).val
  have h : WC m (πw w.val) = R m (CW(m) w).val :=
    facetAuthorQuotientFixedChart_project A m w
  exact (congrArg (R m).symm h).trans ((R m).symm_apply_apply _)

/-- Actual local representative from the true positive w section and
a given phase in the same original monomial kernel. -/
def facetAuthorQuotientRotatedSection (m : Mark) (g : Hk) (q : OW(m)) : W :=
  facetAuthorLevelRotation A g.val (SW(m) (Rad(m) q)).val

local notation "Sg(" m ")" => facetAuthorQuotientRotatedSection A m

theorem facetAuthorQuotientRotatedSection_project (m : Mark) (g : Hk) (q : OW(m)) :
    πw (Sg(m) g q) = q.val := by
  let w := (SW(m) (Rad(m) q)).val
  have h₁ : πw (Sg(m) g q) = πw w :=
    Quotient.sound ((facetAuthorOrbitRel_iff A (Sg(m) g q) w).mpr ⟨g.val,g.property,rfl⟩)
  have h₂ : (WC m).symm (WC m q.val) = πw w :=
    facetAuthorQuotientFixedChart_positive A m (Rad(m) q).property
  exact h₁.trans (h₂.symm.trans ((WC m).left_inv q.property))

def facetAuthorQuotientPointedSection (m : Mark) (w : WW(m)) : OW(m) → W :=
  Sg(m) (GW(m) w)

local notation "SP(" m ")" => facetAuthorQuotientPointedSection A m

theorem facetAuthorQuotientPointedSection_at_projected (m : Mark) (w : WW(m)) :
    SP(m) w (Pwin(m) w) = w.val := by
  unfold facetAuthorQuotientPointedSection facetAuthorQuotientRotatedSection
  rw [facetAuthorQuotientRadialCoordinate_project,← facetAuthorVertexWindowNormalize_eq_section]
  letI := facetAuthorKernelAction A
  change (GW(m) w) • ((GW(m) w)⁻¹ • w.val) = w.val
  rw [smul_smul,mul_inv_cancel,one_smul]

theorem facetAuthorQuotientPointedSection_project (m : Mark) (w : WW(m)) (q : OW(m)) :
    πw (SP(m) w q) = q.val :=
  facetAuthorQuotientRotatedSection_project A m (GW(m) w) q

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "LD" => facetAuthorZeroDiffeomorph A hP hV

/-- Smoothness refers to the previously proved literal author positive
section and to the actual author-level manifold structure. -/
theorem facetAuthorVertexPositiveSection_contMDiff (m : Mark) :
    letI := WA
    ContMDiff (IR(m)) IL ∞ (fun u : BW(m) ↦ (SW(m) u).val) := by
  letI := WA
  letI := ZA
  let f : BW(m) → BZ(m) := BH(m)
  have hf : ContMDiff (IR(m)) (IR(m)) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (BZ(m)) f).mp
    exact (CA(m)).contDiff.contMDiff.comp contMDiff_subtype_val
  have h := (LD).symm.contMDiff.comp
    ((facetVertexPositiveSection_contMDiff_level A m.vertex m.isVertex m.dual hP hV).comp hf)
  have he : (fun u : BW(m) ↦ (LD).symm (SZ(m) (f u)).val) =
      (fun u : BW(m) ↦ (SW(m) u).val) := by
    funext u
    apply (L).injective
    change L ((L).symm (SZ(m) (BH(m) u)).val) = L (SW(m) u).val
    rw [(L).apply_symm_apply]
    exact congrArg Subtype.val (facetAuthorVertexPositiveSection_dilation A
      m.vertex m.isVertex m.dual u).symm
  change ContMDiff (IR(m)) IL ∞ (fun u : BW(m) ↦ (LD).symm (SZ(m) (f u)).val) at h
  rwa [he] at h

theorem facetAuthorQuotientRadialCoordinate_contMDiff (m : Mark) :
    letI := AQ
    ContMDiff IQ (IR(m)) ∞ (Rad(m)) := by
  letI := AQ
  apply (ContMDiff.subtypeVal_comp_iff (BW(m)) (Rad(m))).mp
  have hc : ContMDiff IQ IQ ∞ (fun x : OW(m) ↦ WC m x.val) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := OW(m)) (f := WC m)).mpr
    exact (facetAuthorQuotientFixedChart_contMDiffOn A hP hInt m).contMDiffAt
      ((WC m).open_source.mem_nhds x.property)
  exact (R m).symm.contDiff.contMDiff.comp hc

theorem facetAuthorKernelPhase_contMDiff (g : Hk) :
    letI := WA
    ContMDiff IL IL ∞ (facetAuthorLevelRotation A g.val) := by
  letI := WA
  letI := ZA
  have h := (LD).symm.contMDiff.comp
    ((facetKernelPhase_contMDiff A hP hV g).comp (LD).contMDiff)
  have he : (fun w : W ↦ (LD).symm (facetLevelRotation A g.val (LD w))) =
      facetAuthorLevelRotation A g.val :=
    funext (fun w ↦ by
      change (L).symm (facetLevelRotation A g.val (L w)) = _
      rw [facetAuthorLevelHomeomorph_symm_rotation,(L).symm_apply_apply])
  change ContMDiff IL IL ∞ (fun w : W ↦ (LD).symm (facetLevelRotation A g.val (LD w))) at h
  rwa [he] at h

theorem facetAuthorQuotientRotatedSection_contMDiff (m : Mark) (g : Hk) :
    letI := WA
    letI := AQ
    ContMDiff IQ IL ∞ (Sg(m) g) := by
  letI := WA
  letI := AQ
  exact (facetAuthorKernelPhase_contMDiff A hP hInt g).comp
    ((facetAuthorVertexPositiveSection_contMDiff A hP hInt m).comp
      (facetAuthorQuotientRadialCoordinate_contMDiff A hP hInt m))

theorem facetAuthorQuotientPointedSection_contMDiff (m : Mark) (w : WW(m)) :
    letI := WA
    letI := AQ
    ContMDiff IQ IL ∞ (SP(m) w) :=
  facetAuthorQuotientRotatedSection_contMDiff A hP hInt m (GW(m) w)

/-- For every genuine author-level point, the original projection
admits an actual smooth local section through that point. The section
is the author positive radial formula rotated by that point's phase. -/
theorem facetAuthorOrbitProjection_exists_pointedSection (w : W) :
    letI := WA
    letI := AQ
    ∃ (m : Mark) (q : OW(m)) (s : OW(m) → W),
      q.val = πw w ∧ ContMDiff IQ IL ∞ s ∧ s q = w ∧ ∀ y, πw (s y) = y.val := by
  letI := WA
  letI := AQ
  let m := facetQuotientActualMarkAt A hP hInt (FQ (πw w))
  have hq : πw w ∈ (WC m).source := by
    rw [facetAuthorQuotientFixedChart_source_dilation]
    exact facetQuotientActualMarkAt_mem_source A hP hInt (FQ (πw w))
  have hw : w ∈ facetAuthorVertexLevelWindow A m.vertex := by
    rw [facetAuthorQuotientFixedChart_source] at hq
    have h := Set.ext_iff.mp (facetAuthorVertexQuotientWindow_saturated A m.vertex) w
    exact h.mp hq
  let ww : WW(m) := ⟨w,hw⟩
  exact ⟨m,Pwin(m) ww,SP(m) ww,rfl,
    facetAuthorQuotientPointedSection_contMDiff A hP hInt m ww,
    facetAuthorQuotientPointedSection_at_projected A m ww,
    facetAuthorQuotientPointedSection_project A m ww⟩

#print axioms facetAuthorQuotientRadialCoordinate_project
#print axioms facetAuthorQuotientRotatedSection_project
#print axioms facetAuthorQuotientPointedSection_at_projected
#print axioms facetAuthorQuotientPointedSection_project
#print axioms facetAuthorVertexPositiveSection_contMDiff
#print axioms facetAuthorQuotientRadialCoordinate_contMDiff
#print axioms facetAuthorKernelPhase_contMDiff
#print axioms facetAuthorQuotientRotatedSection_contMDiff
#print axioms facetAuthorQuotientPointedSection_contMDiff
#print axioms facetAuthorOrbitProjection_exists_pointedSection
end CannasHarness.Chapter29ActualFacetAuthorQuotientSmoothSections

import CannasHarness.Chapter24ActualSO3NativeFixedSmoothInclusion
import CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison
import CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion
import CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient

/-! §24.4. The literal fixed quotient has actual radial smooth coordinates
and a smooth projection from its independently constructed regular level.
The previously verified fixed-to-shift map is smooth in both directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedQuotientSmooth

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame
  Chapter24ActualSO3NativeShiftGaugeCoordinates Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftGaugeLocalSmooth
  Chapter24ActualSO3NativeShiftGaugeDiffeomorph Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftGlobalInclusion Chapter24ActualSO3NativeShiftSmoothQuotient
  Chapter24ActualSO3NativeFixedCoadjointLevel Chapter24ActualSO3NativeFixedShiftComparison
  Chapter24ActualSO3NativeFixedLevelAtlas Chapter24ActualSO3NativeFixedSmoothInclusion

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IP" => (𝓘(ℝ,Position))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))
local notation "IG" => (𝓘(ℝ,Skew))

def actualSO3NativeFixedQuotientProjection (x : Position) :
    ActualSO3NativeFixedLevel x → ActualSO3NativeFixedQuotient x := Quotient.mk''

/-- Direct original radial values on the fixed-level phase point. -/
def actualSO3NativeFixedRadialValues (x : Position) (p : ActualSO3NativeFixedLevel x) : ℝ × ℝ :=
  (actualShiftGaugeRadius (actualSO3NativeFixedLevelEmbed x p),
    actualShiftGaugeRadialCovector (actualSO3NativeFixedLevelEmbed x p))

private theorem actualSO3NativeFixedRadialValues_respects (hx : x ≠ 0) :
    ∀ p q : ActualSO3NativeFixedLevel x, actualSO3NativeFixedLevelOrbitRel x p q →
      actualSO3NativeFixedRadialValues x p = actualSO3NativeFixedRadialValues x q := by
  intro p q h
  have h' := (actualShiftGaugeOrbitRel_iff_coordinates hx _ _).mp
    ((actualSO3NativeFixedLevelEmbed_orbitRel_iff x p q).mp h)
  exact congrArg (fun t : ActualShiftRadialPair => (t.1.val,t.2)) h'

/-- The actual chart coordinate is descended from the literal original
phase radius and radial covector, not a transported smooth structure. -/
def actualSO3NativeFixedQuotientCoordinates (hx : x ≠ 0) : ActualSO3NativeFixedQuotient x → ℝ × ℝ :=
  Quotient.lift (actualSO3NativeFixedRadialValues x) (actualSO3NativeFixedRadialValues_respects hx)

theorem actualSO3NativeFixedQuotientCoordinates_mk (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    actualSO3NativeFixedQuotientCoordinates hx (actualSO3NativeFixedQuotientProjection x p) =
      actualSO3NativeFixedRadialValues x p := rfl

theorem actualSO3NativeFixedQuotientCoordinates_comparison (hx : x ≠ 0)
    (q : ActualSO3NativeFixedQuotient x) :
    actualSO3NativeFixedQuotientCoordinates hx q =
      actualShiftQuotientCoordinates hx (actualSO3NativeFixedShiftHomeomorph hx q) :=
  Quotient.inductionOn q (fun _ => rfl)

theorem actualSO3NativeFixedQuotientCoordinates_openEmbedding (hx : x ≠ 0) :
    Topology.IsOpenEmbedding (actualSO3NativeFixedQuotientCoordinates hx) := by
  have hf : actualSO3NativeFixedQuotientCoordinates hx =
      actualShiftQuotientCoordinates hx ∘ actualSO3NativeFixedShiftHomeomorph hx :=
    funext (actualSO3NativeFixedQuotientCoordinates_comparison hx)
  rw [hf]
  exact (actualShiftQuotientCoordinates_openEmbedding hx).comp
    (actualSO3NativeFixedShiftHomeomorph hx).isOpenEmbedding

private theorem fixedQuotient_nonempty (hx : x ≠ 0) : Nonempty (ActualSO3NativeFixedQuotient x) :=
  ⟨Quotient.mk'' (actualSO3NativeFixedRadialSection hx (⟨1,zero_lt_one⟩,0))⟩

private theorem shiftedQuotient_nonempty (hx : x ≠ 0) : Nonempty (ActualShiftGaugeOrbitQuotient x) :=
  ⟨Quotient.mk'' (actualShiftGaugeSection hx ⟨1,zero_lt_one⟩ 0)⟩

/-- The single fixed quotient chart is the direct original radial map.
The source topology is its inherited orbit quotient topology. -/
@[reducible] def actualSO3NativeFixedQuotientChartedSpace (hx : x ≠ 0) :
    ChartedSpace (ℝ × ℝ) (ActualSO3NativeFixedQuotient x) :=
  letI := fixedQuotient_nonempty hx
  (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx).singletonChartedSpace

theorem actualSO3NativeFixedQuotient_isManifold (hx : x ≠ 0) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    IsManifold IQ ∞ (ActualSO3NativeFixedQuotient x) := by
  letI := fixedQuotient_nonempty hx
  exact (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx).isManifold_singleton

theorem actualSO3NativeFixedLevelEmbed_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    letI := actualShiftLevelChartedSpace A
    ContMDiff IP IL ∞ (actualSO3NativeFixedLevelEmbed x) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualCoadjointRotatedChartedSpace A
  have hi : ContMDiff IP IC ∞ (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent) :=
    actualSO3NativeFixedSubtypeVal_smooth hx
  have hb : ContMDiff IP IO ∞ (fun _ : ActualSO3NativeFixedLevel x => actualOrbitBase x) :=
    contMDiff_const
  have h : ContMDiff IP IS ∞ (Subtype.val ∘ actualSO3NativeFixedLevelEmbed x) :=
    hi.prodMk hb
  exact actualShiftLevel_contMDiff_of_subtype A IP (actualSO3NativeFixedLevelEmbed x) h

/-- The physical radial quotient projection from the actual original
fixed-level atlas is smooth, not a stipulation from a quotient equivalence. -/
theorem actualSO3NativeFixedQuotientProjection_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    ContMDiff IP IQ ∞ (actualSO3NativeFixedQuotientProjection x) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualShiftLevelChartedSpace A
  letI := fixedQuotient_nonempty hx
  have h : ContMDiff IP IQ ∞
      (actualSO3NativeFixedQuotientCoordinates hx ∘ actualSO3NativeFixedQuotientProjection x) := by
    change ContMDiff IP IQ ∞
      (Prod.snd ∘ (actualShiftGaugeAmbientCoordinates hx ∘ actualSO3NativeFixedLevelEmbed x))
    have hA : ContMDiff IP (ModelWithCorners.prod IG IQ) ∞
        (actualShiftGaugeAmbientCoordinates hx ∘ actualSO3NativeFixedLevelEmbed x) :=
      (actualShiftGaugeAmbientCoordinates_smooth A).comp (actualSO3NativeFixedLevelEmbed_smooth A)
    exact contMDiff_snd.comp hA
  exact h.of_comp_isOpenEmbedding (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx)

theorem actualSO3NativeFixedShiftHomeomorph_smooth (hx : x ≠ 0) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualShiftQuotientChartedSpace hx
    ContMDiff IQ IQ ∞ (actualSO3NativeFixedShiftHomeomorph hx) := by
  letI := fixedQuotient_nonempty hx
  letI := shiftedQuotient_nonempty hx
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  have hC : ContMDiff IQ IQ ∞ (actualSO3NativeFixedQuotientCoordinates hx) :=
    contMDiff_isOpenEmbedding (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx)
  have he : actualShiftQuotientCoordinates hx ∘ actualSO3NativeFixedShiftHomeomorph hx =
      actualSO3NativeFixedQuotientCoordinates hx :=
    funext (fun q => (actualSO3NativeFixedQuotientCoordinates_comparison hx q).symm)
  have h : ContMDiff IQ IQ ∞
      (actualShiftQuotientCoordinates hx ∘ actualSO3NativeFixedShiftHomeomorph hx) := by
    rw [he]
    exact hC
  exact h.of_comp_isOpenEmbedding (actualShiftQuotientCoordinates_openEmbedding hx)

theorem actualSO3NativeFixedShiftHomeomorph_inverse_smooth (hx : x ≠ 0) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualShiftQuotientChartedSpace hx
    ContMDiff IQ IQ ∞ (actualSO3NativeFixedShiftHomeomorph hx).symm := by
  letI := fixedQuotient_nonempty hx
  letI := shiftedQuotient_nonempty hx
  letI := actualShiftQuotientChartedSpace hx
  let E := actualSO3NativeFixedShiftHomeomorph hx
  have hC : ContMDiff IQ IQ ∞ (actualShiftQuotientCoordinates hx) :=
    contMDiff_isOpenEmbedding (actualShiftQuotientCoordinates_openEmbedding hx)
  have he : actualSO3NativeFixedQuotientCoordinates hx ∘ E.symm =
      actualShiftQuotientCoordinates hx := by
    funext q
    change actualSO3NativeFixedQuotientCoordinates hx (E.symm q) = _
    rw [actualSO3NativeFixedQuotientCoordinates_comparison]
    exact congrArg (actualShiftQuotientCoordinates hx) (E.apply_symm_apply q)
  have h : ContMDiff IQ IQ ∞ (actualSO3NativeFixedQuotientCoordinates hx ∘ E.symm) := by
    rw [he]
    exact hC
  exact h.of_comp_isOpenEmbedding (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx)

/-- The actual fixed-side physical section at positive radial coordinates,
with values in the original fixed angular level. -/
def actualSO3NativeFixedQuotientSection (hx : x ≠ 0) :
    ActualSO3NativeFixedQuotient x → ActualSO3NativeFixedLevel x :=
  actualSO3NativeFixedRadialSection hx ∘
    (actualShiftGaugeOrbitHomeomorph hx ∘ actualSO3NativeFixedShiftHomeomorph hx)

theorem actualSO3NativeFixedQuotientSection_rightInverse (hx : x ≠ 0) :
    RightInverse (actualSO3NativeFixedQuotientSection hx) (actualSO3NativeFixedQuotientProjection x) := by
  intro q
  let E := actualSO3NativeFixedShiftHomeomorph hx
  have he : E.symm (E q) =
      Quotient.mk'' (actualSO3NativeFixedRadialSection hx (actualShiftGaugeOrbitHomeomorph hx (E q))) :=
    actualSO3NativeFixedShiftEquiv_inverse_radial hx (E q)
  exact he.symm.trans (E.symm_apply_apply q)

theorem actualSO3NativeFixedQuotientSection_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualSO3NativeFixedLevelChartedSpace hx
    ContMDiff IQ IP ∞ (actualSO3NativeFixedQuotientSection hx) := by
  letI := fixedQuotient_nonempty hx
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualCoadjointRotatedChartedSpace A
  let c := actualSO3NativeFixedQuotientCoordinates hx
  let f := actualSO3NativeFixedQuotientSection hx
  let R : ℝ × ℝ → NativeCotangent := fun t => (actualShiftGaugeSectionFormula hx t).1
  have hC : ContMDiff IQ IQ ∞ c :=
    contMDiff_isOpenEmbedding (actualSO3NativeFixedQuotientCoordinates_openEmbedding hx)
  have hR : ContMDiffOn IQ IC ∞ R actualShiftGaugePositivePlane :=
    (contMDiff_fst : ContMDiff IS IC ∞ (@Prod.fst NativeCotangent (ActualAxialOrbit x))).comp_contMDiffOn
      (actualShiftGaugeSectionFormula_smooth A)
  have hPos : MapsTo c univ actualShiftGaugePositivePlane := by
    intro q _
    change actualSO3NativeFixedQuotientCoordinates hx q ∈ actualShiftGaugePositivePlane
    rw [actualSO3NativeFixedQuotientCoordinates_comparison]
    exact (actualShiftQuotientOpenHomeomorph hx (actualSO3NativeFixedShiftHomeomorph hx q)).property
  have h : ContMDiff IQ IC ∞ (R ∘ c) :=
    contMDiffOn_univ.mp (hR.comp hC.contMDiffOn hPos)
  have he : (Subtype.val ∘ f) = R ∘ c := by
    funext q
    change (actualSO3NativeFixedQuotientSection hx q).val =
      (actualShiftGaugeSectionFormula hx (actualSO3NativeFixedQuotientCoordinates hx q)).1
    rw [actualSO3NativeFixedQuotientCoordinates_comparison]
    rfl
  exact actualSO3NativeFixed_contMDiff_of_subtype hx IQ f (by rw [he]; exact h)

/-- The same already-checked topological comparison in both original
smooth radial charts. No symplectic equivalence is asserted here. -/
def actualSO3NativeFixedShiftDiffeomorph (hx : x ≠ 0) :
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualShiftQuotientChartedSpace hx
    ActualSO3NativeFixedQuotient x ≃ₘ⟮IQ,IQ⟯ ActualShiftGaugeOrbitQuotient x := by
  letI := actualSO3NativeFixedQuotientChartedSpace hx
  letI := actualShiftQuotientChartedSpace hx
  exact ⟨(actualSO3NativeFixedShiftHomeomorph hx).toEquiv,
    actualSO3NativeFixedShiftHomeomorph_smooth hx,actualSO3NativeFixedShiftHomeomorph_inverse_smooth hx⟩

#print axioms actualSO3NativeFixedQuotientCoordinates_mk
#print axioms actualSO3NativeFixedQuotient_isManifold
#print axioms actualSO3NativeFixedLevelEmbed_smooth
#print axioms actualSO3NativeFixedQuotientProjection_smooth
#print axioms actualSO3NativeFixedQuotientSection_rightInverse
#print axioms actualSO3NativeFixedQuotientSection_smooth
#print axioms actualSO3NativeFixedShiftDiffeomorph

end CannasHarness.Chapter24ActualSO3NativeFixedQuotientSmooth

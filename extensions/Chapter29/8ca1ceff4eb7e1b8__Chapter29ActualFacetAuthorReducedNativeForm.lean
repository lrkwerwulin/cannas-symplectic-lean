import CannasHarness.Chapter29AuthorReducedNativePullbackCalculus
import CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
import CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29AuthorReducedNativePullbackCalculus

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "EM" => (K → ℂ)
local notation "IQ" => 𝓘(ℝ,EM)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt
local notation "ΩZ" => facetActualReducedNativeForm A hP hInt

/-- The actual two-form on the author's own native quotient, pulled
back from the already proved normalized reduced form by the exact F. -/
def facetAuthorReducedNativeForm :
    letI := AQ
    Form EM QW 2 := by
  letI := AQ
  letI := ZQ
  exact Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ

local notation "ΩW" => facetAuthorReducedNativeForm A hP hInt

theorem facetAuthorReduced_preferredChart_target (q : QW) :
    letI := AQ
    letI := ZQ
    (chartAt EM q).target = (chartAt EM (FQ q)).target := by
  letI := AQ
  letI := ZQ
  change ((FQ).toOpenPartialHomeomorph.trans (chartAt EM (FQ q))).target = _
  rw [OpenPartialHomeomorph.trans_target]
  simp

theorem facetAuthorReduced_preferredChart_symm_comp (q : QW) :
    letI := AQ
    letI := ZQ
    (FQ : QW → QZ) ∘ (chartAt EM q).symm = (chartAt EM (FQ q)).symm := by
  letI := AQ
  letI := ZQ
  funext y
  change FQ ((FQ).symm ((chartAt EM (FQ q)).symm y)) = _
  exact (FQ).apply_symm_apply _

/-- In the *actual preferred charts*, the form coefficients become
the already verified normalized coefficients on the entire true target. -/
theorem facetAuthorReducedNativeForm_inChart_eqOn (q : QW) :
    letI := AQ
    letI := ZQ
    EqOn (Form.inChart ΩW q) (Form.inChart ΩZ (FQ q)) (chartAt EM q).target := by
  letI := AQ
  letI := ZQ
  letI := facetAuthorQuotientNative_isManifold A hP hInt
  intro y hy
  let cw := chartAt EM q
  have hc : ContMDiffOn IQ IQ ∞ (cw.symm : EM → QW) cw.target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas EM q))
  have hc' : MDifferentiableAt IQ IQ (cw.symm : EM → QW) y :=
    (hc.contMDiffAt (cw.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IQ IQ (FQ : QW → QZ) (cw.symm y) :=
    (DF).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  change (Form.pullback (E := EM) (F := EM) (cw.symm : EM → QW)
    (Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ)) y = _
  rw [authorReduced_pullback_comp_at y hc' hF ΩZ]
  have he : (FQ : QW → QZ) ∘ cw.symm = (chartAt EM (FQ q)).symm :=
    facetAuthorReduced_preferredChart_symm_comp A hP hInt q
  rw [he]
  rfl

theorem facetAuthorReducedNativeForm_isSmooth :
    letI := AQ
    Form.IsSmooth ΩW := by
  letI := AQ
  letI := ZQ
  intro q
  have h := facetActualReducedNativeForm_isSmooth A hP hInt (FQ q)
  rw [← facetAuthorReduced_preferredChart_target A hP hInt q] at h
  exact h.congr (facetAuthorReducedNativeForm_inChart_eqOn A hP hInt q)

theorem facetAuthorReducedNativeForm_isClosed :
    letI := AQ
    Form.IsClosed ΩW := by
  letI := AQ
  letI := ZQ
  intro q y hy
  have hy' : y ∈ (chartAt EM (FQ q)).target := by
    rw [← facetAuthorReduced_preferredChart_target A hP hInt q]
    exact hy
  rw [extDerivWithin_congr' (facetAuthorReducedNativeForm_inChart_eqOn A hP hInt q) hy,
    facetAuthorReduced_preferredChart_target A hP hInt q]
  exact facetActualReducedNativeForm_isClosed A hP hInt (FQ q) y hy'

theorem facetAuthorReducedNativeForm_eval (q : QW) (u v : EM) :
    letI := AQ
    letI := ZQ
    Form.eval₂ ΩW q u v =
      Form.eval₂ ΩZ (FQ q)
        (mfderiv IQ IQ (FQ : QW → QZ) q u) (mfderiv IQ IQ (FQ : QW → QZ) q v) := by
  letI := AQ
  letI := ZQ
  change ΩZ (FQ q) (fun i ↦ mfderiv IQ IQ (FQ : QW → QZ) q (![u,v] i)) =
    ΩZ (FQ q) ![mfderiv IQ IQ (FQ : QW → QZ) q u,mfderiv IQ IQ (FQ : QW → QZ) q v]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem facetAuthorReducedNativeForm_isNondegenerate :
    letI := AQ
    Form.IsNondegenerate ΩW := by
  letI := AQ
  letI := ZQ
  intro q u hu
  let d : EM ≃L[ℝ] EM := (DF).mfderivToContinuousLinearEquiv (by simp) q
  have hz : Form.IsNondegenerate ΩZ := facetActualReducedNativeForm_isNondegenerate A hP hInt
  have h : d u = 0 := hz (FQ q) (d u) (fun t ↦ by
    obtain ⟨v,rfl⟩ := d.surjective t
    have hv := hu v
    rw [facetAuthorReducedNativeForm_eval A hP hInt q u v] at hv
    exact hv)
  exact d.injective (h.trans d.map_zero.symm)

/-- The actual author's quotient carries a genuine symplectic form. -/
def facetAuthorReducedNativeSymplecticForm :
    letI := AQ
    letI := facetAuthorQuotientNative_isManifold A hP hInt
    SymplecticForm EM QW := by
  letI := AQ
  letI := facetAuthorQuotientNative_isManifold A hP hInt
  exact ⟨ΩW,facetAuthorReducedNativeForm_isSmooth A hP hInt,
    facetAuthorReducedNativeForm_isClosed A hP hInt,
    facetAuthorReducedNativeForm_isNondegenerate A hP hInt⟩

theorem facetAuthorReducedDiffeomorph_isSymplectomorphism :
    letI := AQ
    letI := ZQ
    letI := facetAuthorQuotientNative_isManifold A hP hInt
    letI := facetQuotientOriginal_isManifold A hP hInt
    IsSymplectomorphism (facetAuthorReducedNativeSymplecticForm A hP hInt)
      (facetActualReducedNativeSymplecticForm A hP hInt) (DF) :=
  rfl

#print axioms facetAuthorReducedNativeForm
#print axioms facetAuthorReduced_preferredChart_target
#print axioms facetAuthorReduced_preferredChart_symm_comp
#print axioms facetAuthorReducedNativeForm_inChart_eqOn
#print axioms facetAuthorReducedNativeForm_isSmooth
#print axioms facetAuthorReducedNativeForm_isClosed
#print axioms facetAuthorReducedNativeForm_eval
#print axioms facetAuthorReducedNativeForm_isNondegenerate
#print axioms facetAuthorReducedNativeSymplecticForm
#print axioms facetAuthorReducedDiffeomorph_isSymplectomorphism
end CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm

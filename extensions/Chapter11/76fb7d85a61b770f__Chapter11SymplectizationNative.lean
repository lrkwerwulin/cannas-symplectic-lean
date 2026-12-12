import CannasHarness.Chapter11SymplectizationCoordinate
import CannasHarness.Chapter11NativeExactOneForm
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The printed contact symplectization on the original product manifold
No Euclidean replacement or assumed normal chart is used. The primitive
is literally exp(t) times the actual pullback of the contact one-form. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SymplectizationNative
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
  Ch11SymplectizationCoordinate Ch11NativeExactOneForm
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,E × ℝ)
local instance productCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance
-- Keep normed model domains on their genuine stock self atlas. The
-- polymorphic product-chart instance above must not override that atlas.
local instance modelProductSelf : ChartedSpace (E × ℝ) (E × ℝ) := chartedSpaceSelf (E × ℝ)
local instance productSmooth : IsManifold IP ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IE) (I' := IR) M ℝ

def primitive (α : Form E M 1) : Form (E × ℝ) (M × ℝ) 1 := fun p =>
  Real.exp p.2 • (Form.pullback (E := E × ℝ) (fun q : M × ℝ => q.1) α) p

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem productChart_target (p : M × ℝ) :
    (chartAt (E × ℝ) p).target = (chartAt E p.1).target ×ˢ univ := rfl

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inverseProductChart_apply (p : M × ℝ) (z : E × ℝ) :
    (chartAt (E × ℝ) p).symm z = ((chartAt E p.1).symm z.1,z.2) := rfl

/-- The actual native derivative of the product inverse chart. -/
theorem inverseProductChart_derivative (p : M × ℝ) (z : E × ℝ)
    (hz : z ∈ (chartAt (E × ℝ) p).target) :
    mfderiv IP IP (chartAt (E × ℝ) p).symm z =
      (chartInverseDerivative p.1 z.1).prodMap (ContinuousLinearMap.id ℝ ℝ) := by
  have hz₁ : z.1 ∈ (chartAt E p.1).target := hz.1
  have heS : ContMDiffAt IE IE ∞ (chartAt E p.1).symm z.1 :=
    (contMDiffOn_chart_symm z.1 hz₁).contMDiffAt
      ((chartAt E p.1).open_target.mem_nhds hz₁)
  have he : MDifferentiableAt IE IE (chartAt E p.1).symm z.1 := heS.mdifferentiableAt (by simp)
  have hf : HasMFDerivAt IP IE (Prod.fst : E × ℝ → E) z (ContinuousLinearMap.fst ℝ E ℝ) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hg : HasMFDerivAt IP IR (Prod.snd : E × ℝ → ℝ) z (ContinuousLinearMap.snd ℝ E ℝ) :=
    hasFDerivAt_snd.hasMFDerivAt
  have hd := (he.hasMFDerivAt.comp z hf).prodMk hg
  have h := hd.mfderiv
  rw [← modelWithCornersSelf_prod] at h
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The literal primitive evaluated on the original product tangent. -/
theorem primitive_eval (α : Form E M 1) (p : M × ℝ) (v : E × ℝ) :
    Form.eval₁ (primitive α) p v = Real.exp p.2 * Form.eval₁ α p.1 v.1 := by
  have hD : mfderiv IP IE (Prod.fst : M × ℝ → M) p = ContinuousLinearMap.fst ℝ E ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  change Real.exp p.2 * ((α p.1).compContinuousLinearMap
    (mfderiv IP IE (Prod.fst : M × ℝ → M) p)) ![v] = Real.exp p.2 * (α p.1) ![v.1]
  rw [hD,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  apply congrArg (α p.1)
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

/-- The native chart covector is exactly the differentiated model
exp(t) times the pulled-back original covector, throughout the chart. -/
theorem primitive_chartCovector (α : Form E M 1) (p : M × ℝ) (z : E × ℝ)
    (hz : z ∈ (chartAt (E × ℝ) p).target) :
    chartCovector (primitive α) p z = expCovector (chartCovector α p.1) z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [chartCovector_eval,inverseProductChart_apply]
  have hDv : chartInverseDerivative p z v = (chartInverseDerivative p.1 z.1 v.1,v.2) := by
    have hh := DFunLike.congr_fun (inverseProductChart_derivative p z hz) v
    change chartInverseDerivative p z v = (chartInverseDerivative p.1 z.1 v.1,v.2) at hh
    exact hh
  rw [hDv,primitive_eval,expCovector_apply,chartCovector_eval]


/-- The literal native primitive has smooth coefficients on every atlas chart. -/
theorem primitive_isSmooth (α : Form E M 1) (hα : α.IsSmooth) :
    (primitive α).IsSmooth := by
  intro p
  have ha : ContDiffOn ℝ ∞ (chartCovector α p.1) (chartAt E p.1).target :=
    (unbundleOne (E := E)).contDiff.comp_contDiffOn (hα p.1)
  have hb := expCovector_contDiffOn ha
  have hc : ContDiffOn ℝ ∞
      (fun z : E × ℝ => (unbundleOne (E := E × ℝ)).symm
        (expCovector (chartCovector α p.1) z))
      ((chartAt E p.1).target ×ˢ univ) :=
    (unbundleOne (E := E × ℝ)).symm.contDiff.comp_contDiffOn hb
  rw [← productChart_target p] at hc
  apply hc.congr
  intro z hz
  apply (unbundleOne (E := E × ℝ)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact primitive_chartCovector α p z hz

/-- Equality on the actual open chart target also identifies the actual
first jets, rather than merely the values at the base point. -/
theorem primitive_dCoordinate (α : Form E M 1) (p : M × ℝ) (z : E × ℝ)
    (hz : z ∈ (chartAt (E × ℝ) p).target) (u v : E × ℝ) :
    dCoordinate (chartCovector (primitive α) p) z u v =
      dCoordinate (expCovector (chartCovector α p.1)) z u v := by
  have he : chartCovector (primitive α) p =ᶠ[𝓝 z]
      expCovector (chartCovector α p.1) := by
    filter_upwards [(chartAt (E × ℝ) p).open_target.mem_nhds hz] with y hy
    exact primitive_chartCovector α p y hy
  unfold dCoordinate
  rw [he.fderiv_eq]

/-- Nondegeneracy of the genuine manifold exterior derivative, obtained
from the original contact condition and the vertical product direction. -/
theorem primitive_exterior_nondegenerate (α : Form E M 1) (hα : α.IsContactForm) :
    (primitive α).exteriorDerivative.IsNondegenerate := by
  intro p u hu
  let z : E × ℝ := chartAt (E × ℝ) p p
  have hz : z ∈ (chartAt (E × ℝ) p).target :=
    (chartAt (E × ℝ) p).map_source (mem_chart_source (E × ℝ) p)
  have hz₁ : z.1 ∈ (chartAt E p.1).target := hz.1
  have ha : ContDiffOn ℝ ∞ (chartCovector α p.1) (chartAt E p.1).target :=
    (unbundleOne (E := E)).contDiff.comp_contDiffOn (hα.1 p.1)
  have hDiff : DifferentiableAt ℝ (chartCovector α p.1) z.1 :=
    (ha.contDiffAt ((chartAt E p.1).open_target.mem_nhds hz₁)).differentiableAt (by simp)
  have hR := chartCovector_contact_regular α hα p.1 hz₁
  apply expCovector_nondegenerate (chartCovector α p.1) z hDiff hR.1 hR.3 u
  intro v
  rw [← primitive_dCoordinate α p z hz u v]
  have hβ : (primitive α).IsSmoothOn univ := by
    intro q
    simpa only [preimage_univ,inter_univ] using primitive_isSmooth α hα.1 q
  exact (chartCovector_exterior_eval_base isOpen_univ (primitive α) hβ p (mem_univ p) u v).trans (hu v)

/-- Cannas Proposition11.2, print64/PDF72:b008, in the literal original
native formulation. No normal-form, Reeb, compactness, or closedness
premise is added to the contact-form hypothesis. -/
theorem proposition11_2 (α : Form E M 1) : symplectizationStatement α := by
  intro hα
  change (primitive α).exteriorDerivative.IsSymplectic
  have hβ := primitive_isSmooth α hα.1
  exact ⟨oneFormExterior_smooth _ hβ,oneFormExterior_closed _ hβ,
    primitive_exterior_nondegenerate α hα⟩

end CannasHarness.Smooth.Ch11SymplectizationNative

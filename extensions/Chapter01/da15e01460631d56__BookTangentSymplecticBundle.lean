import CannasHarness.CodexAIGCChapter01Manifold
import CannasHarness.CodexAIGCChapter13SymplecticBundle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Actual tangent symplectic vector bundle
Cannas §13.1, print p.74 / PDF82 b006–b007. The given tangent 2-form,
not a replacement object, is the smooth nondegenerate bundle form. The
identification with the stock tangent trivialization is checked. This
adapter alone does not assert local triviality of the compatible locus. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Set
open scoped Bundle Manifold ContDiff
namespace CannasHarness.Smooth.BookTangentSymplecticBundle

open Ch13Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "Alt" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- The fixed model norm on the tangent fibers, used only in this
scope. It does not declare any Riemannian norm on the manifold. -/
scoped instance tangentModelNormedAddCommGroup (q : M) :
    NormedAddCommGroup (TangentSpace IE q) :=
  inferInstanceAs (NormedAddCommGroup E)

scoped instance tangentModelNormedSpace (q : M) :
    NormedSpace ℝ (TangentSpace IE q) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- The actual stock tangent trivialization reads the original two-form
as its pullback along the inverse chart. -/
theorem tangentFormInTrivialization_eq (w : Form E M 2) (a q : M)
    (hq : q ∈ (chartAt E a).source) :
    formInTrivialization (F := E) (TangentSpace IE) w a q =
      Form.inChart w a (chartAt E a q) := by
  let e := chartAt E a
  let D : E →L[ℝ] E := mfderiv IE IE e.symm (e q)
  have hD : (trivializationAt E (TangentSpace IE) a).symmL ℝ q = D := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id,
      Function.id_comp] using (TangentBundle.symmL_trivializationAt (I := IE) hq)
  change (show Alt from w q).compContinuousLinearMap
    (show E →L[ℝ] E from (trivializationAt E (TangentSpace IE) a).symmL ℝ q) =
    (show Alt from w (e.symm (e q))).compContinuousLinearMap D
  rw [hD]
  exact congrArg (fun x : M => (show Alt from w x).compContinuousLinearMap D) (e.left_inv hq).symm

/-- A smooth nondegenerate (not necessarily closed) two-form gives
the genuine symplectic structure on the tangent vector bundle. -/
def tangentSymplecticBundle (w : Form E M 2) (hS : w.IsSmooth) (hN : w.IsNondegenerate) :
    SymplecticVectorBundle (E := E) (F := E) (TangentSpace (M := M) IE) where
  form := w
  smooth a := by
    let e := chartAt E a
    have hMaps : MapsTo e e.source e.target := fun _ hq => e.map_source hq
    have hC : ContMDiffOn IE 𝓘(ℝ,Alt) ∞ (fun q => Form.inChart w a (e q)) e.source :=
      (hS a).contMDiffOn.comp contMDiffOn_chart hMaps
    change ContMDiffOn IE 𝓘(ℝ,Alt) ∞
      (formInTrivialization (F := E) (TangentSpace IE) w a) e.source
    exact hC.congr (fun q hq => tangentFormInTrivialization_eq w a q hq)
  nondegenerate := hN

end CannasHarness.Smooth.BookTangentSymplecticBundle

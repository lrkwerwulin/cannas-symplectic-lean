import CannasHarness.CodexAIGCUnnumbered25CircleGaugePairing
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The degree-(0,1) exterior Leibniz law for the project's actual forms. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem ch25_differential_eval (X : M → ℝ) (p : M) (u : E) :
    Form.eval₁ (ch25Differential X) p u = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) X p u :=
  rfl

private theorem ch25_alt_smulRight_eval (L : E →L[ℝ] ℝ) (a : E [⋀^Fin 1]→L[ℝ] ℝ)
    (u v : E) :
    ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight a) ![u,v] =
      L u * a ![v] - L v * a ![u] := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hv : Fin.removeNth 0 (![u,v] : Fin 2 → E) = ![v] := by
    funext i
    fin_cases i <;> rfl
  have hu : Fin.removeNth 1 (![u,v] : Fin 2 → E) = ![u] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, hu]
  simp [ContinuousLinearMap.smulRight_apply, sub_eq_add_neg]

/-- Leibniz for a smooth scalar times a smooth one-form, with the
existing intrinsic chart-based exterior derivative. -/
theorem ch25ExteriorDerivative_function_smul (X : M → ℝ) (a : Form E M 1)
    (hX : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X) (ha : Form.IsSmooth a) :
    Form.exteriorDerivative (fun p => X p • a p) =
      ch25WedgeOne (ch25Differential X) a + fun p => X p • Form.exteriorDerivative a p := by
  funext p
  let e := chartAt E p
  let U := e.target
  let q := e p
  have hp : p ∈ e.source := mem_chart_source E p
  have hq : q ∈ U := e.map_source hp
  have hback : e.symm q = p := e.left_inv hp
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm q
  let f : E → ℝ := X ∘ e.symm
  let α : E → E [⋀^Fin 1]→L[ℝ] ℝ := Form.inChart a p
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) X p
  let df : E →L[ℝ] ℝ := fderivWithin ℝ f U q
  have hU : UniqueDiffWithinAt ℝ U q := e.open_target.uniqueDiffOn q hq
  have hchart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hB : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm q :=
    (contMDiffAt_symm_of_mem_maximalAtlas hchart hq).mdifferentiableAt (by simp)
  have hX' := hX.mdifferentiableAt (x := e.symm q) (by simp)
  have hf : DifferentiableAt ℝ f q :=
    (hX'.comp q hB).differentiableAt
  have hdf : df = L.comp B := by
    have hh := mfderiv_comp q hX' hB
    rw [mfderiv_eq_fderiv] at hh
    have hp' : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) X (e.symm q) : E →L[ℝ] ℝ) = L :=
      congrArg (fun y : M => show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) X y) hback
    exact (hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin hU).trans
      (hh.trans (congrArg (fun K : E →L[ℝ] ℝ => K.comp B) hp'))
  have hBC : B.comp C = ContinuousLinearMap.id ℝ E := by
    exact OpenPartialHomeomorph.MDifferentiable.symm_comp_deriv
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ,E)) (chart_mem_atlas E p)) hp
  have hcoef : Form.inChart (fun z => X z • a z) p = fun y => f y • α y := by
    funext y
    let T : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
    let D : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM T
    let a₁ : E [⋀^Fin 1]→L[ℝ] ℝ := a (e.symm y)
    change D (f y • a₁) = f y • D a₁
    exact map_smul D _ _
  have hα : DifferentiableWithinAt ℝ α U q :=
    ((ha p) q hq).differentiableWithinAt (by simp)
  have hderiv :
      fderivWithin ℝ (fun y => f y • α y) U q =
        df.smulRight (α q) + f q • fderivWithin ℝ α U q := by
    have hd := (hf.differentiableWithinAt.hasFDerivWithinAt.smul hα.hasFDerivWithinAt).fderivWithin hU
    exact hd.trans (add_comm _ _)
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 1)
  have hderiv₂ : extDerivWithin (Form.inChart (fun z => X z • a z) p) U q =
      A (df.smulRight (α q)) + f q • extDerivWithin α U q := by
    rw [hcoef, extDerivWithin, hderiv]
    change A _ = _
    rw [map_add, map_smul]
    rfl
  let D : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM C
  have hfx : f q = X p := congrArg X hback
  have htop := congrArg D hderiv₂
  have hmain : D (A (df.smulRight (α q))) =
      (show E [⋀^Fin 2]→L[ℝ] ℝ from ch25WedgeOne (ch25Differential X) a p) := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : ![v 0,v 1] = v := by
      funext i
      fin_cases i <;> rfl
    let u := v 0
    let w := v 1
    suffices he : D (A (df.smulRight (α q))) ![u,w] =
        Form.eval₂ (ch25WedgeOne (ch25Differential X) a) p u w by
      exact (congrArg (D (A (df.smulRight (α q)))) hv).symm.trans
        (he.trans (congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from
          ch25WedgeOne (ch25Differential X) a p) hv))
    have hC (z : E) : df (C z) = L z :=
      (congrArg (fun K : E →L[ℝ] ℝ => K (C z)) hdf).trans
        (congrArg (fun K : E →L[ℝ] E => L (K z)) hBC)
    have hαC (z : E) : α q ![C z] = Form.eval₁ a p z := by
      let t : E [⋀^Fin 1]→L[ℝ] ℝ := a (e.symm q)
      change t (B ∘ ![C z]) = _
      have ht : t = (show E [⋀^Fin 1]→L[ℝ] ℝ from a p) :=
        congrArg (fun b : M => show E [⋀^Fin 1]→L[ℝ] ℝ from a b) hback
      have hvec : (⇑B ∘ ![C z]) = ![z] := by
        funext i
        fin_cases i
        exact congrArg (fun K : E →L[ℝ] E => K z) hBC
      exact (congrArg t hvec).trans (congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![z]) ht)
    have H := ch25_alt_smulRight_eval df (α q) (C u) (C w)
    change D (A (df.smulRight (α q))) ![u,w] = _
    have hvec : (⇑C ∘ ![u,w]) = ![C u,C w] := by
      funext i
      fin_cases i <;> rfl
    have hd : D (A (df.smulRight (α q))) ![u,w] =
        A (df.smulRight (α q)) ![C u,C w] :=
      congrArg (A (df.smulRight (α q))) hvec
    refine hd.trans (H.trans ?_)
    rw [hC, hC, hαC, hαC, ch25WedgeOne_eval, ch25_differential_eval, ch25_differential_eval]
    rfl
  change D (extDerivWithin (Form.inChart (fun z => X z • a z) p) U q) =
    (show E [⋀^Fin 2]→L[ℝ] ℝ from ch25WedgeOne (ch25Differential X) a p) +
      X p • D (extDerivWithin α U q)
  exact htop.trans (by rw [map_add, map_smul, hmain, hfx])


/-- The printed affine curvature moment component needs Stokes for the
specified surface integration functional, but does not assume Leibniz. -/
theorem ch25CircleGauge_affineMoment_hasDerivAt_of_stokes
    [FiniteDimensional ℝ E] [CompactSpace M]
    (integral : Form E M 2 →ₗ[ℝ] ℝ) (hdim : Module.finrank ℝ E = 2)
    (hStokes : ∀ (X : M → ℝ) (a : Form E M 1),
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X → Form.IsSmooth a →
      integral (Form.exteriorDerivative (fun p => X p • a p)) = 0)
    (F₀ : Form E M 2) (A a : Form E M 1) (X : M → ℝ) (t : ℝ)
    (hA : Form.IsSmooth A) (ha : Form.IsSmooth a)
    (hX : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ X) :
    HasDerivAt (fun s => ch25CurvaturePairing integral (ch25AffineCurvature F₀ (A+s • a)) X)
      (ch25VariationPairing integral (ch25CircleGaugeGenerator X) a) t :=
  ch25CircleGauge_affineMoment_hasDerivAt
    ⟨hdim, hStokes, ch25ExteriorDerivative_function_smul⟩ F₀ A a X t hA ha hX

#print axioms ch25ExteriorDerivative_function_smul
#print axioms ch25CircleGauge_affineMoment_hasDerivAt_of_stokes

end CannasHarness.Smooth

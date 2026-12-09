import CannasHarness.CodexAIGCUnnumbered26TorusSlice

/-! §26.4 p.175 b012: chart smoothness of the literal torus angle area. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26TorusTranslation

local instance torusSmoothCharts : ChartedSpace TorusModel Torus :=
  prodChartedSpace CircleModel Circle CircleModel Circle

local instance torusSmoothManifold : IsManifold 𝓘(ℝ,TorusModel) ∞ Torus := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
  exact IsManifold.prod Circle Circle


private abbrev T1 := TorusModel [⋀^Fin 1]→L[ℝ] ℝ
private abbrev T2 := TorusModel [⋀^Fin 2]→L[ℝ] ℝ

private def conjMulIm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

private theorem coe_smooth :
    ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

private theorem angle_pullback_chart_smooth (π : Torus → Circle)
    (hπ : ContMDiff 𝓘(ℝ,TorusModel) 𝓘(ℝ,CircleModel) ∞ π) (p : Torus) :
    ContDiffOn ℝ ∞ (Form.inChart (Form.pullback (E := TorusModel) π angleForm) p)
      (chartAt TorusModel p).target := by
  let e := chartAt TorusModel p
  let f : TorusModel → ℂ := fun y => (π (e.symm y) : ℂ)
  have hf : ContDiffOn ℝ ∞ f e.target :=
    ((coe_smooth.comp hπ).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ,TorusModel)))).contDiffOn
  let L := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TorusModel) (F := ℝ) (0 : Fin 1)
  have hcoeff : ContDiffOn ℝ ∞ (fun y => (conjMulIm (f y)).comp (fderiv ℝ f y)) e.target :=
    (conjMulIm.contDiff.comp_contDiffOn hf).clm_comp
      (hf.fderiv_of_isOpen e.open_target (by simp))
  have hg : ContDiffOn ℝ ∞ (fun y => L ((conjMulIm (f y)).comp (fderiv ℝ f y))) e.target :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hcoeff
  apply hg.congr
  intro y hy
  have hchart : ContMDiffAt 𝓘(ℝ,TorusModel) 𝓘(ℝ,TorusModel) ∞ e.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ,TorusModel)) y hy).contMDiffAt
      (e.open_target.mem_nhds hy))
  have hd := mfderiv_comp y
    ((coe_smooth.comp hπ).mdifferentiableAt (by simp))
    (hchart.mdifferentiableAt (by simp))
  have hd' := mfderiv_comp (e.symm y)
    (coe_smooth.mdifferentiableAt (by simp))
    (hπ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,hd'] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  change conjMulIm (f y) _ = conjMulIm (f y) _
  congr 1
  exact (congrArg (fun A : TorusModel →L[ℝ] ℂ => A (v 0)) hd).symm

/-- The literal area tensor is chart smooth. -/
theorem angleArea_smooth : angleArea.IsSmooth := by
  let α := Form.pullback (E := TorusModel) (@Prod.fst Circle Circle) angleForm
  let β := Form.pullback (E := TorusModel) (@Prod.snd Circle Circle) angleForm
  have hfst : ContMDiff 𝓘(ℝ,TorusModel) 𝓘(ℝ,CircleModel) ∞ (@Prod.fst Circle Circle) := by
    rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ,TorusModel) 𝓘(ℝ,CircleModel) ∞ (@Prod.snd Circle Circle) := by
    rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := CircleModel) (F := CircleModel)]
    exact contMDiff_snd
  intro p
  let e := chartAt TorusModel p
  let L := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TorusModel) (F := ℝ) (0 : Fin 1)
  let a (y : TorusModel) : TorusModel →L[ℝ] ℝ := L.symm (Form.inChart α p y)
  let b (y : TorusModel) : T1 := Form.inChart β p y
  let A : (TorusModel →L[ℝ] T1) →L[ℝ] T2 := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ TorusModel ℝ (n := 1)
  have ha : ContDiffOn ℝ ∞ a e.target :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (angle_pullback_chart_smooth _ hfst p)
  have hb : ContDiffOn ℝ ∞ b e.target := angle_pullback_chart_smooth _ hsnd p
  have hag : ContDiffOn ℝ ∞ (fun y => (a y).smulRight (b y)) e.target := ha.smulRight hb
  have hg : ContDiffOn ℝ ∞ (fun y => A ((a y).smulRight (b y))) e.target := by
    change ContDiffOn ℝ ∞ (A ∘ fun y => (a y).smulRight (b y)) e.target
    exact A.contDiff.comp_contDiffOn hag
  apply hg.congr
  intro y _
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  let d : TorusModel →L[ℝ] TorusModel := mfderiv 𝓘(ℝ,TorusModel) 𝓘(ℝ,TorusModel) e.symm y
  let aa : Form TorusModel Torus 1 := fun _ => Form.inChart α p y
  let bb : Form TorusModel Torus 1 := fun _ => Form.inChart β p y
  have hdv : (fun i : Fin 2 => d (![v 0,v 1] i)) = ![d (v 0),d (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change ch25WedgeOne α β (e.symm y) (fun i => d (![v 0,v 1] i)) =
    Form.eval₂ (ch25WedgeOne aa bb) p (v 0) (v 1)
  rw [hdv]
  change Form.eval₂ (ch25WedgeOne α β) (e.symm y) (d (v 0)) (d (v 1)) = _
  rw [ch25WedgeOne_eval, ch25WedgeOne_eval]
  have hd1 (x : TorusModel) : (fun i : Fin 1 => d (![x] i)) = ![d x] := by
    funext i
    fin_cases i
    rfl
  let a' : T1 := α (e.symm y)
  let b' : T1 := β (e.symm y)
  change a' ![d (v 0)] * b' ![d (v 1)] - a' ![d (v 1)] * b' ![d (v 0)] =
    a' (fun i => d (![v 0] i)) * b' (fun i => d (![v 1] i)) -
      a' (fun i => d (![v 1] i)) * b' (fun i => d (![v 0] i))
  rw [hd1, hd1]

end CannasHarness.Smooth.Ch26TorusTranslation

#print axioms CannasHarness.Smooth.Ch26TorusTranslation.angleArea_smooth

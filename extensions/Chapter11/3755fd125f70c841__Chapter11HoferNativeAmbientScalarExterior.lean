import CannasHarness.Chapter11HoferNativeFirstOrderSupremum

/-! True Leibniz rule for a variable scalar times a smooth native
one-form on a manifold. The verified model product rule is transported
back through the actual inverse chart derivative at the point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem native_manifold_scalar_one_form_exterior_eval
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) (B : Form E M 1) (hB : B.IsSmooth)
    (p : M) (v w : E) :
    Form.eval₂ (Form.exteriorDerivative (fun x=>c x • B x)) p v w=
      (show ℝ from mfderiv IE IR c p v)*Form.eval₁ B p w -
        (show ℝ from mfderiv IE IR c p w)*Form.eval₁ B p v+
        c p*Form.eval₂ (Form.exteriorDerivative B) p v w := by
  let e := chartAt E p
  let y : E := e p
  let D : E→L[ℝ]E := mfderiv IE IE e p
  let K : E→L[ℝ]E := mfderiv IE IE e.symm y
  let f : E→ℝ := c∘e.symm
  let b : E→(E [⋀^Fin 1]→L[ℝ]ℝ) := Form.inChart B p
  have hp : p∈e.source := mem_chart_source E p
  have hy : y∈e.target := e.map_source hp
  have hry : e.symm y=p := e.left_inv hp
  have hInv : K.comp D=ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hp
  have hs : ContMDiffAt IE IE ∞ e.symm y :=
    ((contMDiffOn_chart_symm (I:=IE) (n:=∞)) y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hd : MDifferentiableAt IE IE e p := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hp
  have hf : ContDiffAt ℝ ∞ f y := ((hc (e.symm y)).comp y hs).contDiffAt
  have hb : DifferentiableAt ℝ b y := by
    change DifferentiableAt ℝ (Form.inChart B p) y
    exact ((hB p y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hfG : f∘(e : M→E) =ᶠ[𝓝 p] c := by
    filter_upwards [e.open_source.mem_nhds hp] with z hz
    exact congrArg c (e.left_inv hz)
  have hfD : MDifferentiableAt IE IR f y :=
    (hf.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hComp := mfderiv_comp (f:=(e : M→E)) (g:=f) p hfD hd
  rw [mfderiv_eq_fderiv] at hComp
  have hChain := hComp.symm.trans (hfG.mfderiv_eq (I:=IE) (I':=IR))
  have hDf (ξ : E) : fderiv ℝ f y (D ξ)=mfderiv IE IR c p ξ :=
    congrArg (fun L : E→L[ℝ]ℝ=>L ξ) hChain
  have hβ (ξ : E) : Form.eval₁ b y (D ξ)=Form.eval₁ B p ξ := by
    change B (e.symm y) (fun i=>K (![D ξ] i))=B p ![ξ]
    rw [hry]
    apply congrArg
    funext i
    fin_cases i
    exact congrArg (fun L : E→L[ℝ]E=>L ξ) hInv
  have h_at (A : Form E M 1) :
      Form.eval₂ (Form.exteriorDerivative A) p v w =
        Form.eval₂ (Form.exteriorDerivative (Form.inChart A p)) y (D v) (D w) := by
    unfold Form.eval₂
    rw [exteriorDerivative_model]
    change extDerivWithin (Form.inChart A p) e.target y (fun i=>D (![v,w] i))=
      extDeriv (Form.inChart A p) y ![D v,D w]
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  have hWeighted : Form.inChart (fun x=>c x • B x) p = fun t=>f t • b t := by
    funext t
    apply ContinuousAlternatingMap.ext
    intro q
    rfl
  rw [h_at, hWeighted, actual_cutoff_one_form_leibniz f b y (D v) (D w)
    (hf.differentiableAt (by simp)) hb,hDf,hDf,hβ,hβ,←h_at]
  rw [show f y=c p from congrArg c hry]

#print axioms native_manifold_scalar_one_form_exterior_eval
end CannasHarness.Smooth.Ch11HoferNativeBubble

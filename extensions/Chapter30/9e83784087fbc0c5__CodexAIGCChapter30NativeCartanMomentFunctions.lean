import CannasHarness.CodexAIGCChapter30NativeDeRhamFlowCurvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Homework 23(3), p206:b002 and §22.1 p142:b005: genuine smooth
functions as zero-forms, and global circle invariance of a Hamiltonian
for the radian generator. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open scoped ContDiff Manifold
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The genuine degree-zero form with coefficient equal to the function. -/
def nativeFunctionForm (f : M → ℝ) : Form E M 0 :=
  fun p => (show NativeAlt E 0 from constOfIsEmpty ℝ E (Fin 0) (f p))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeFunctionForm_apply (f : M → ℝ) (p : M) (v : Fin 0 → E) :
    (show NativeAlt E 0 from nativeFunctionForm (E := E) f p) v = f p := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeInChart_functionForm (f : M → ℝ) (p : M) :
    Form.inChart (nativeFunctionForm (E := E) f) p =
      fun y => constOfIsEmpty ℝ E (Fin 0) (f ((chartAt E p).symm y)) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem nativeFunctionForm_isSmooth (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    (nativeFunctionForm (E := E) f).IsSmooth := by
  intro p y hy
  rw [nativeInChart_functionForm]
  have hI : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have hF := ((hf ((chartAt E p).symm y)).comp y hI).contDiffAt
  let L := (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.contDiff.contDiffAt.comp y hF).contDiffWithinAt

theorem nativeFunctionForm_derivative_eval (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (p : M) (v : E) :
    Form.eval₁ (nativeFunctionForm (E := E) f).exteriorDerivative p v =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p : E →L[ℝ] ℝ) v := by
  let c := chartAt E p
  let y := c p
  have hp := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  let g : E → ℝ := f ∘ c.symm
  let Df : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p
  let Ie : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y
  let De : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  have he : c.symm y = p := c.left_inv hp
  have hI : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have hF : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (c.symm y) := by
    rw [he]; exact (hf p).mdifferentiableAt (by simp)
  have hD : fderiv ℝ g y = Df.comp Ie := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (f ∘ c.symm) y = _
    have H := mfderiv_comp y hF (hI.mdifferentiableAt (by simp))
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (f ∘ c.symm) y : E →L[ℝ] ℝ) =
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (c.symm y)).comp Ie at H
    rwa [he] at H
  change (extDerivWithin (Form.inChart (nativeFunctionForm (E := E) f) p) c.target y)
    (fun i => De (![v] i)) = Df v
  rw [nativeInChart_functionForm]
  have hd : extDerivWithin (fun z : E => constOfIsEmpty ℝ E (Fin 0) (g z)) c.target y =
      ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g y) := by
    rw [extDerivWithin, fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy), ← extDeriv]
    exact extDeriv_constOfIsEmpty g y
  change (extDerivWithin (fun z : E => constOfIsEmpty ℝ E (Fin 0) (g z)) c.target y)
    (fun i => De (![v] i)) = Df v
  rw [hd,hD]
  change Df (Ie (De v)) = Df v
  have hi : Ie.comp De = ContinuousLinearMap.id ℝ E := chart_inv_comp_deriv p hp
  have hv : Ie (De v) = v := DFunLike.congr_fun hi v
  rw [hv]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeFunctionForm_invariant_iff (a : NativeCircleAction E M) (f : M → ℝ) :
    a.Invariant (nativeFunctionForm (E := E) f) ↔ ∀ g p, f (a.act g p) = f p := by
  constructor
  · intro h g p
    exact congrArg (fun A : Form E M 0 => (show NativeAlt E 0 from A p) Fin.elim0) (h g)
  · intro h g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact h g p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeInsertion_two_eval (a : NativeCircleAction E M) (ω₀ : Form E M 2) (p : M) (v : E) :
    Form.eval₁ (a.insert ω₀) p v = Form.eval₂ ω₀ p (a.generator p) v := by
  change (show NativeAlt E 2 from ω₀ p).curryLeft (a.generator p) ![v] = _
  rw [curryLeft_apply_apply]
  rfl

/-- The textbook's positive convention for the literal circle generator,
expressed as an equality of actual smooth forms. -/
def NativeCircleHamiltonianEquation (a : NativeCircleAction E M)
    (ω₀ : Form E M 2) (μ : M → ℝ) : Prop :=
  (nativeFunctionForm (E := E) μ).exteriorDerivative = a.insert ω₀

/-- The textbook's global moment-map conditions for the genuine circle,
with trivial coadjoint representation. -/
def NativeCircleMomentMap (a : NativeCircleAction E M) (ω₀ : Form E M 2) (μ : M → ℝ) : Prop :=
  NativeCircleHamiltonianEquation a ω₀ μ ∧ ∀ g p, μ (a.act g p) = μ p

/-- A normalized Hamiltonian for the actual radian field is globally
invariant, not merely infinitesimally invariant. -/
theorem nativeCircleHamiltonian_invariant (a : NativeCircleAction E M)
    (ω₀ : Form E M 2) (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (h : NativeCircleHamiltonianEquation a ω₀ μ) :
    ∀ g p, μ (a.act g p) = μ p := by
  intro g p
  let f : ℝ → ℝ := μ ∘ a.orbitCurve p
  have hf : Differentiable ℝ f := (hμ.comp (a.orbitCurve_smooth p)).contDiff.differentiable (by simp)
  have hfd (t : ℝ) : deriv f t = 0 := by
    let q := a.orbitCurve p t
    have hd := mfderiv_comp t ((hμ q).mdifferentiableAt (by simp))
      ((a.orbitCurve_smooth p t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have H := congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) hd
    change fderiv ℝ f t 1 =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ q : E →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.orbitCurve p) t : ℝ →L[ℝ] E) (1:ℝ)) at H
    rw [a.timeAction_velocity] at H
    change fderiv ℝ f t 1 =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ q : E →L[ℝ] ℝ) (a.generator q) at H
    rw [← nativeFunctionForm_derivative_eval μ hμ q, h, nativeInsertion_two_eval] at H
    have hzero : Form.eval₂ ω₀ q (a.generator q) (a.generator q) = 0 := by
      change (show NativeAlt E 2 from ω₀ q) ![a.generator q,a.generator q] = 0
      exact (show NativeAlt E 2 from ω₀ q).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [hzero] at H
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := f) (x := t)).symm.trans H
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  have he := is_const_of_deriv_eq_zero hf hfd t 0
  change μ (a.orbitCurve p t) = μ (a.orbitCurve p 0) at he
  rw [a.orbitCurve_zero] at he
  exact he

theorem nativeCircleMomentMap_iff_equation (a : NativeCircleAction E M)
    (ω₀ : Form E M 2) (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) :
    NativeCircleMomentMap a ω₀ μ ↔ NativeCircleHamiltonianEquation a ω₀ μ :=
  ⟨fun h => h.1, fun h => ⟨h,nativeCircleHamiltonian_invariant a ω₀ μ hμ h⟩⟩

end CannasHarness.Smooth.Ch30CartanPrincipal

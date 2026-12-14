import CannasHarness.Chapter11HoferNativeCutoffEnergy
import CannasHarness.Chapter30ActualCechNativeRefinement
import CannasHarness.Chapter30ActualBookCechGauge
import CannasHarness.Chapter27NativeSmoothClosedPullback
import CannasHarness.Chapter30ActualFreeOriginalQuotientSignedTransition
import CannasHarness.Chapter30ActualNativeRawBandAffineReduction

/-! A real scalar times a native one-form in its true manifold chart.
The actual two-slot product rule fixes the sign for the basic DH
correction and no interface postulates a wedge or a closed form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch27NativePullback Ch16LocalExteriorCalculus Ch11HoferEnergy
open Ch30ActualFreeOriginalReduction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual smooth variable scalar multiplication of a one-form. -/
theorem actual_native_coupling_scaled_one_smooth [IsManifold IM ∞ M]
    (f : M→ℝ) (hf : ContMDiff IM IR ∞ f) (A : Form E M 1) (hA : A.IsSmooth) :
    (show Form E M 1 from fun p=>f p • A p).IsSmooth := by
  apply (book_native_cech_smoothOn_univ _).mp
  apply book_native_cech_patch_weight_smoothOn univ univ isOpen_univ isOpen_univ f hf (subset_univ _) A
  rw [univ_inter]
  exact (book_native_cech_smoothOn_univ _).mpr hA

/-- Evaluating the native exterior derivative is genuine evaluation of
the ordinary model exterior derivative at the actual chart jet. -/
theorem actual_native_coupling_exterior_at_chart (A : Form E M 1) (p : M) (u v : E) :
    let c := chartAt E p
    let J : E→L[ℝ]E := mfderiv IM IM c p
    Form.eval₂ (Form.exteriorDerivative A) p u v=
      Form.eval₂ (Form.exteriorDerivative (Form.inChart A p)) (c p) (J u) (J v) := by
  let c := chartAt E p
  let y := c p
  let J : E→L[ℝ]E := mfderiv IM IM c p
  have hy : y∈c.target := c.map_source (mem_chart_source E p)
  have hD : extDerivWithin (Form.inChart A p) c.target y=
      extDeriv (Form.inChart A p) y := by
    rw [extDerivWithin,extDeriv,fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  change ((extDerivWithin (Form.inChart A p) c.target y).compContinuousLinearMap J) ![u,v]=_
  rw [hD]
  change (extDeriv (Form.inChart A p) y) (fun i=>J (![u,v] i))=
    (Form.exteriorDerivative (Form.inChart A p) y) ![J u,J v]
  rw [exteriorDerivative_model]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The true native product rule in both ordered tangent slots.
In particular d(f A)(X,v) has the minus sign when df(X)=0. -/
theorem actual_native_coupling_scaled_one_leibniz [IsManifold IM ∞ M]
    (f : M→ℝ) (hf : ContMDiff IM IR ∞ f) (A : Form E M 1) (hA : A.IsSmooth)
    (p : M) (u v : E) :
    Form.eval₂ (Form.exteriorDerivative (fun x=>f x • A x)) p u v=
      (show E→L[ℝ]ℝ from mfderiv IM IR f p) u * Form.eval₁ A p v -
        (show E→L[ℝ]ℝ from mfderiv IM IR f p) v * Form.eval₁ A p u +
        f p * Form.eval₂ (Form.exteriorDerivative A) p u v := by
  let c := chartAt E p
  let y := c p
  let J : E→L[ℝ]E := mfderiv IM IM c p
  let K : E→L[ℝ]E := mfderiv IM IM c.symm y
  let g : E→ℝ := f∘c.symm
  let a := Form.inChart A p
  have hs : p∈c.source := mem_chart_source E p
  have ht : y∈c.target := c.map_source hs
  have hcs : MDifferentiableAt IM IM (c:M→E) p :=
    ((contMDiffOn_chart (I:=IM) (n:=∞) p hs).contMDiffAt (c.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hct : ContMDiffAt IM IM ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IM) (n:=∞) y ht).contMDiffAt (c.open_target.mem_nhds ht)
  have hl : c.symm ∘ c =ᶠ[𝓝 p] (id:M→M) := by
    filter_upwards [c.open_source.mem_nhds hs] with q hq
    exact c.left_inv hq
  have hK : K.comp J=ContinuousLinearMap.id ℝ E :=
    (mfderiv_comp p (hct.mdifferentiableAt (by simp)) hcs).symm.trans
      ((hl.mfderiv_eq (I:=IM) (I':=IM)).trans mfderiv_id)
  have hgs : ContMDiffAt IM IR ∞ g y := hf.contMDiffAt.comp y hct
  have hfg : g∘c =ᶠ[𝓝 p] f := by
    filter_upwards [hl] with q hq
    exact congrArg f hq
  have hfJ : (fderiv ℝ g y).comp J=(show E→L[ℝ]ℝ from mfderiv IM IR f p) := by
    have hh := (mfderiv_comp p (hgs.mdifferentiableAt (by simp)) hcs).symm.trans
      (hfg.mfderiv_eq (I:=IM) (I':=IR))
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hg0 : g y=f p := congrArg f (c.left_inv hs)
  have hA1 (w : E) : Form.eval₁ a y (J w)=Form.eval₁ A p w := by
    have he := book_native_eval_one_pullback (E:=E) c.symm A y (J w)
    change Form.eval₁ a y (J w)=Form.eval₁ A (c.symm y) (K (J w)) at he
    exact he.trans (congrArg₂ (fun x : M=>fun w : E=>Form.eval₁ A x w)
      (c.left_inv hs) (DFunLike.congr_fun hK w))
  have hAs : DifferentiableAt ℝ a y :=
    ((hA p).contDiffAt (c.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hIn : Form.inChart (show Form E M 1 from fun x=>f x • A x) p=
      (show Form E E 1 from fun x=>g x • a x) := by
    funext x
    ext z
    rfl
  rw [actual_native_coupling_exterior_at_chart (fun x=>f x • A x) p u v]
  change Form.eval₂ (Form.exteriorDerivative (Form.inChart (fun x=>f x • A x) p)) y (J u) (J v)=_
  rw [hIn,actual_cutoff_one_form_leibniz g a y (J u) (J v) (hgs.contDiffAt.differentiableAt (by simp)) hAs,
    hA1 u,hA1 v,hg0,← actual_native_coupling_exterior_at_chart A p u v]
  exact congrArg₂ (fun a b : ℝ=>a*Form.eval₁ A p v-b*Form.eval₁ A p u+
    f p*Form.eval₂ (Form.exteriorDerivative A) p u v) (DFunLike.congr_fun hfJ u) (DFunLike.congr_fun hfJ v)

theorem actual_native_coupling_add_closed [IsManifold IM ∞ M]
    {k : ℕ} (A B : Form E M k) (hA : A.IsSmooth) (hB : B.IsSmooth)
    (ha : A.IsClosed) (hb : B.IsClosed) :
    (A+B).IsSmooth ∧ (A+B).IsClosed := by
  have hA' := (book_native_cech_smoothOn_univ A).mpr hA
  have hB' := (book_native_cech_smoothOn_univ B).mpr hB
  have hS := (book_native_cech_smoothOn_univ _).mp
    (book_native_cech_form_add_smoothOn A B univ hA' hB')
  refine ⟨hS,native_closed_of_exterior_zero _ hS ?_⟩
  intro p
  rw [book_native_cech_patch_exterior_add A B univ isOpen_univ hA' hB' p (mem_univ p),
    book_native_cech_exterior_at_of_closed A ha,book_native_cech_exterior_at_of_closed B hb,add_zero]

#print axioms actual_native_coupling_scaled_one_smooth
#print axioms actual_native_coupling_exterior_at_chart
#print axioms actual_native_coupling_scaled_one_leibniz
#print axioms actual_native_coupling_add_closed
end CannasHarness.Smooth.Ch30ActualBasicBand

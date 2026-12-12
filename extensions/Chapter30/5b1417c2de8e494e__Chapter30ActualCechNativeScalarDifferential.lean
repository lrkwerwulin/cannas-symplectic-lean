import CannasHarness.Chapter30ActualCechPatchFormCutoff
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Treat a genuine local potential as an ordinary native
zero-form. Its exterior derivative is evaluated by the actual
native tangent derivative, and the ordinary native second
derivative vanishes on the real open patch. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def bookNativeCechZeroForm (f : B→ℝ) : Form E B 0 :=
  fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IB p) (Fin 0) (f p)

def bookNativeCechDifferential (f : B→ℝ) : Form E B 1 :=
  Form.exteriorDerivative (bookNativeCechZeroForm f)

theorem book_native_cech_zeroForm_inChart (f : B→ℝ) (p : B) :
    Form.inChart (bookNativeCechZeroForm (E:=E) f) p =
      fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((chartAt E p).symm y)) := by
  funext y
  ext v
  rfl

theorem book_native_cech_differential_eval [IsManifold 𝓘(ℝ,E) ∞ B]
    (f : B→ℝ) (p : B) (hf : ContMDiffAt IB IR ∞ f p) (u : E) :
    Form.eval₁ (bookNativeCechDifferential f) p u=
      (show E→L[ℝ]ℝ from mfderiv IB IR f p) u := by
  let c := chartAt E p
  let y := c p
  let L : E→L[ℝ]E := mfderiv IB IB c p
  let g : E→ℝ := f∘c.symm
  have hcS : p∈c.source := mem_chart_source E p
  have hy : y∈c.target := c.map_source hcS
  have hcI : ContMDiffAt IB IB ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IB) (x:=p)).contMDiffAt (c.open_target.mem_nhds hy)
  have hgy : ContMDiffAt IB IR ∞ g y := by
    have hff : ContMDiffAt IB IR ∞ f (c.symm y) := (c.left_inv hcS).symm ▸ hf
    exact hff.comp y hcI
  let a : E→(E [⋀^Fin 0]→L[ℝ]ℝ) := Form.inChart (bookNativeCechZeroForm f) p
  have ha : a=fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z) :=
    book_native_cech_zeroForm_inChart f p
  let L₀ := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearMap
  have ha' : a=L₀∘g := ha
  have haD : fderiv ℝ a y=L₀.comp (fderiv ℝ g y) := by
    rw [ha']
    exact (L₀.hasFDerivAt.comp y (hgy.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hJ : (show E→L[ℝ]ℝ from mfderiv IB IR f p)=(fderiv ℝ g y).comp L := by
    have hc : ContMDiffOn IB IB ∞ c c.source := contMDiffOn_chart
    have hEq : g∘(c : B→E) =ᶠ[𝓝 p] f := by
      filter_upwards [c.open_source.mem_nhds hcS] with q hq
      exact congrArg f (c.left_inv hq)
    have H := mfderiv_comp p (hgy.mdifferentiableAt (by simp))
      ((hc.contMDiffAt (c.open_source.mem_nhds hcS)).mdifferentiableAt (by simp))
    change mfderiv IB IR (g∘(c:B→E)) p= _ at H
    rw [hEq.mfderiv_eq (I:=IB) (I':=IR),mfderiv_eq_fderiv] at H
    exact H
  change extDerivWithin a c.target y ((L:E→E)∘ ![u])=_
  calc
    _ = (fderiv ℝ g y) (L u) := by
      unfold extDerivWithin
      rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy),haD,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one]
      simp only [Fin.val_zero,pow_zero,one_smul]
      rfl
    _ = _ := (DFunLike.congr_fun hJ u).symm

theorem book_native_cech_oneForm_ext_of_eval (A B' : Form E B 1) (x : B)
    (h : ∀ u : E,Form.eval₁ A x u=Form.eval₁ B' x u) : A x=B' x := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0]=v := by funext i; fin_cases i; rfl
  have he := h (v 0)
  change A x ![v 0]=B' x ![v 0] at he
  rwa [hv] at he

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem book_native_cech_zeroForm_smoothOn
    (U : Set B) (hU : IsOpen U) (f : B→ℝ) (hf : ContMDiffOn IB IR ∞ f U) :
    (bookNativeCechZeroForm (E:=E) f).IsSmoothOn U := by
  intro b y hy
  let c := chartAt E b
  have hC : ContMDiffAt IB IB ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IB) (x:=b)).contMDiffAt (c.open_target.mem_nhds hy.1)
  have hF : ContDiffAt ℝ ∞ (f∘c.symm) y :=
    ((hf.contMDiffAt (hU.mem_nhds hy.2)).comp y hC).contDiffAt
  rw [book_native_cech_zeroForm_inChart]
  exact (((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv).contDiff.contDiffAt.comp y hF).contDiffWithinAt

theorem book_native_cech_differential_smoothOn
    (U : Set B) (hU : IsOpen U) (f : B→ℝ) (hf : ContMDiffOn IB IR ∞ f U) :
    (bookNativeCechDifferential (E:=E) f).IsSmoothOn U :=
  book_native_cech_patch_exterior_smoothOn U hU _ (book_native_cech_zeroForm_smoothOn U hU f hf)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B] in
/-- Closedness in the true original chart implies vanishing
of the actual exterior tensor, independently of circle geometry. -/
theorem book_native_cech_exterior_at_of_closed {k : ℕ}
    (A : Form E B k) (hA : A.IsClosed) (x : B) : Form.exteriorDerivative A x=0 := by
  let c := chartAt E x
  let L : E→L[ℝ]E := mfderiv IB IB c x
  have hz := hA x (c x) (c.map_source (mem_chart_source E x))
  change (extDerivWithin (Form.inChart A x) c.target (c x)).compContinuousLinearMap L=0
  rw [hz]
  ext v
  rfl

theorem book_native_cech_exterior_differential_zero
    (U : Set B) (hU : IsOpen U) (f : B→ℝ) (hf : ContMDiffOn IB IR ∞ f U)
    (x : B) (hx : x∈U) : Form.exteriorDerivative (bookNativeCechDifferential (E:=E) f) x=0 := by
  obtain ⟨C,hC,he⟩ := book_native_cech_patch_form_global_germ U hU _
    (book_native_cech_zeroForm_smoothOn U hU f hf) x hx
  have hg := book_native_cech_exterior_eventuallyEq (bookNativeCechZeroForm f) C x he
  have hEq := (book_native_cech_exterior_eventuallyEq _ _ x hg).self_of_nhds
  exact hEq.trans (book_native_cech_exterior_at_of_closed _
    (Ch16LocalExteriorCalculus.exteriorDerivative_isClosed C hC) x)

#print axioms book_native_cech_differential_eval
#print axioms book_native_cech_oneForm_ext_of_eval
#print axioms book_native_cech_zeroForm_smoothOn
#print axioms book_native_cech_differential_smoothOn
#print axioms book_native_cech_exterior_at_of_closed
#print axioms book_native_cech_exterior_differential_zero
end CannasHarness.Smooth.Ch30NativeChern

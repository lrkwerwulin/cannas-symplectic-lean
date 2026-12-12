import CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
import CannasHarness.Chapter16LocalExteriorCalculus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualLocalNativeComparisonClosed
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
variable {k : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualNativeExterior_eq_zero_of_closed
    (A:Form E M k) (hA:A.IsClosed) (p:M) :
    Form.exteriorDerivative A p=0 := by
  let c := chartAt E p
  let d : E→L[ℝ]E := mfderiv I₀ I₀ c p
  have h : extDerivWithin (Form.inChart A p) c.target (c p)=0 :=
    hA p (c p) (c.map_source (mem_chart_source E p))
  change (extDerivWithin (Form.inChart A p) c.target (c p)).compContinuousLinearMap d=0
  rw [h]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Intrinsic linearity at the actual point, requiring only
local differentiability of the actual chart coefficients. -/
theorem actualNativeExterior_sub_at
    (A B:Form E M k) (p:M)
    (hA:DifferentiableWithinAt ℝ (Form.inChart A p) (chartAt E p).target ((chartAt E p) p))
    (hB:DifferentiableWithinAt ℝ (Form.inChart B p) (chartAt E p).target ((chartAt E p) p)) :
    Form.exteriorDerivative (A-B) p=Form.exteriorDerivative A p-Form.exteriorDerivative B p := by
  let c := chartAt E p
  let y := c p
  let d : E→L[ℝ]E := mfderiv I₀ I₀ c p
  let L : (E→L[ℝ](E [⋀^Fin k]→L[ℝ]ℝ))→L[ℝ](E [⋀^Fin (k+1)]→L[ℝ]ℝ) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  have hU : UniqueDiffWithinAt ℝ c.target y :=
    c.open_target.uniqueDiffWithinAt (c.map_source (mem_chart_source E p))
  have he : extDerivWithin (Form.inChart (A-B) p) c.target y=
      extDerivWithin (Form.inChart A p) c.target y-extDerivWithin (Form.inChart B p) c.target y := by
    rw [actualNativeInChart_sub]
    change L (fderivWithin ℝ (Form.inChart A p-Form.inChart B p) c.target y)=
      L (fderivWithin ℝ (Form.inChart A p) c.target y)-L (fderivWithin ℝ (Form.inChart B p) c.target y)
    rw [fderivWithin_sub hU hA hB]
    apply ContinuousAlternatingMap.ext
    intro vs
    simp only [L,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,sub_apply,ContinuousAlternatingMap.sub_apply,
      smul_sub,Finset.sum_sub_distrib]
  change (extDerivWithin (Form.inChart (A-B) p) c.target y).compContinuousLinearMap d=
    (extDerivWithin (Form.inChart A p) c.target y).compContinuousLinearMap d-
      (extDerivWithin (Form.inChart B p) c.target y).compContinuousLinearMap d
  rw [he]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable [FiniteDimensional ℝ E]

/-- Actual exterior derivative zero of the source comparison
difference on its genuine open source. This applies even though
the actual partial comparison is not smooth away from that
source, and makes no extension-to-the-ambient assumption. -/
theorem actualNativeComparisonDifference_exterior_zero
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M k) (B:Form F N k)
    (hA:A.IsSmooth) (hCA:A.IsClosed) (hB:B.IsSmooth) (hCB:B.IsClosed)
    (p:M) (hp:p∈C.source) :
    Form.exteriorDerivative (Form.pullback (C:M→N) B-A) p=0 := by
  let c := chartAt E p
  let y := c p
  let W := actualNativeCoefficientDomain (E:=E) C.source p
  let P : Form E M k := Form.pullback (C:M→N) B
  have hcs : p∈c.source := mem_chart_source E p
  have hy : y∈c.target := c.map_source hcs
  have hYP : c.symm y=p := c.left_inv hcs
  have hU : c.symm y∈C.source := hYP.symm ▸ hp
  have hyW : y∈W := ⟨hy,hU⟩
  have hPW : ContDiffOn ℝ ∞ (Form.inChart P p) W :=
    actualNativeLocalPullback_coefficients_smooth (C:M→N) B hB C.source
      C.open_source C.contMDiffOn_toFun p
  have hP : DifferentiableWithinAt ℝ (Form.inChart P p) c.target y :=
    ((hPW y hyW).contDiffAt ((actualNativeCoefficientDomain_open C.source C.open_source p).mem_nhds hyW)
      |>.differentiableAt (by simp)).differentiableWithinAt
  have hA' : DifferentiableWithinAt ℝ (Form.inChart A p) c.target y :=
    (hA p y hy).differentiableWithinAt (by simp)
  have hDP : Form.exteriorDerivative P p=0 := by
    have hh := exteriorDerivative_pullback_onOpen (C:M→N) C.open_source C.contMDiffOn_toFun B hB p hp
    exact hh.trans (by rw [actualNativeExterior_eq_zero_of_closed B hCB (C p)]; rfl)
  change Form.exteriorDerivative (P-A) p=0
  rw [actualNativeExterior_sub_at P A p hP hA',hDP,actualNativeExterior_eq_zero_of_closed A hCA p,sub_zero]

/-- Actual local smooth and closed data for the exact native
comparison between arbitrary symplectic manifolds. -/
theorem actualNativeSymplecticComparisonDifference_smooth_closed [FiniteDimensional ℝ F]
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (η₀:SymplecticForm E M) (η₁:SymplecticForm F N) :
    let Δ := Form.pullback (C:M→N) η₁.form-η₀.form
    (∀p:M,ContDiffOn ℝ ∞ (Form.inChart Δ p) (actualNativeCoefficientDomain (E:=E) C.source p)) ∧
      ∀p∈C.source,Form.exteriorDerivative Δ p=0 :=
  ⟨actualNativeComparisonDifference_coefficients_smooth C η₀.form η₁.form η₀.isSymplectic.1 η₁.isSymplectic.1,
    actualNativeComparisonDifference_exterior_zero C η₀.form η₁.form η₀.isSymplectic.1 η₀.isSymplectic.2.1
      η₁.isSymplectic.1 η₁.isSymplectic.2.1⟩

end CannasHarness.Chapter28ActualLocalNativeComparisonClosed

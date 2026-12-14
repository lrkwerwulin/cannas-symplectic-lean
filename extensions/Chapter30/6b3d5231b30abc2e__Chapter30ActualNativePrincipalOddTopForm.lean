import CannasHarness.Chapter30ActualPrincipalPhysicalTopTensor
import CannasHarness.Chapter27NativeSmoothClosedPullback
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Smoothness and actual scalar transport of the previously constructed
odd principal top tensor. Neither tensor normalization nor its frame
calibration is reintroduced as an axiom or counted as a new theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30ActualReferenceTopFrame Ch30NativeChern Ch30BookCircle

section Wedge
variable {F P X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {k : ℕ}

/-- The already verified horizontal-first wedge, now as an actual
global covariant alternating section. -/
def actualNativeWedgeRightOne (T : Form F P k) (α : Form F P 1) : Form F P (k+1) :=
  fun p => bookNativeWedgeRightOne (E:=F) (T p) (bookNativeOneTensorLinear (E:=F) (α p))

theorem book_native_one_tensor_linear_comp (D : X→L[ℝ]F)
    (A : F [⋀^Fin 1]→L[ℝ]ℝ) :
    bookNativeOneTensorLinear (A.compContinuousLinearMap D) = (bookNativeOneTensorLinear A).comp D := by
  ext v
  rw [ContinuousLinearMap.comp_apply,book_native_one_tensor_linear_eval,
    book_native_one_tensor_linear_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem actual_native_wedge_right_one_inChart
    (T : Form F P k) (α : Form F P 1) (p : P) (x : F) :
    Form.inChart (actualNativeWedgeRightOne T α) p x =
      bookNativeWedgeRightOne (Form.inChart T p x) (bookNativeOneTensorLinear (Form.inChart α p x)) := by
  let c := (chartAt F p).symm
  let D : F→L[ℝ]F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c x
  change (bookNativeWedgeRightOne (E:=F) (T (c x)) (bookNativeOneTensorLinear (E:=F) (α (c x)))).compContinuousLinearMap D =
    bookNativeWedgeRightOne ((T (c x)).compContinuousLinearMap D)
      (bookNativeOneTensorLinear ((show F [⋀^Fin 1]→L[ℝ]ℝ from α (c x)).compContinuousLinearMap D))
  rw [book_native_one_tensor_linear_comp]
  let a := bookNativeOneTensorLinear (E:=F) (α (c x))
  let V := (show F [⋀^Fin k]→L[ℝ]ℝ from T (c x))
  change (((-1 : ℝ)^k) • bookNativeOneWedge a V).compContinuousLinearMap D =
    ((-1 : ℝ)^k) • bookNativeOneWedge (a.comp D) (V.compContinuousLinearMap D)
  have h := book_native_one_wedge_pullback D a V
  ext v
  exact congrArg (fun r : ℝ=>((-1 : ℝ)^k)*r) (DFunLike.congr_fun h v)

def bookNativeOneTensorLinearCLM : (F [⋀^Fin 1]→L[ℝ]ℝ)→L[ℝ](F→L[ℝ]ℝ) :=
  ContinuousLinearMap.compL ℝ F (F [⋀^Fin 0]→L[ℝ]ℝ) ℝ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ F ℝ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=F) (F:=ℝ) (n:=0)).toContinuousLinearMap

theorem book_native_one_tensor_linear_clm (A : F [⋀^Fin 1]→L[ℝ]ℝ) :
    bookNativeOneTensorLinearCLM A=bookNativeOneTensorLinear A := rfl

theorem actual_native_wedge_right_one_smooth [FiniteDimensional ℝ F]
    (T : Form F P k) (α : Form F P 1) (hT : T.IsSmooth) (hα : α.IsSmooth) :
    (actualNativeWedgeRightOne T α).IsSmooth := by
  intro p
  let U := (chartAt F p).target
  have hA : ContDiffOn ℝ ∞ (fun x=>bookNativeOneTensorLinear (Form.inChart α p x)) U := by
    simp_rw [←book_native_one_tensor_linear_clm]
    exact (bookNativeOneTensorLinearCLM : _→L[ℝ](F→L[ℝ]ℝ)).contDiff.comp_contDiffOn (hα p)
  have hL : ContDiffOn ℝ ∞
      (fun x => (bookNativeOneTensorLinear (Form.inChart α p x)).smulRight (Form.inChart T p x)) U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    simp_rw [ContinuousLinearMap.smulRight_apply]
    exact (hA.clm_apply contDiffOn_const).smul (hT p)
  have h := ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ).contDiff.comp_contDiffOn hL).const_smul ((-1:ℝ)^k)
  exact h.congr (fun x _ => (actual_native_wedge_right_one_inChart T α p x))

theorem book_native_wedge_right_one_smul (r : ℝ) (T : F [⋀^Fin k]→L[ℝ]ℝ) (a : F→L[ℝ]ℝ) :
    bookNativeWedgeRightOne (r • T) a = r • bookNativeWedgeRightOne T a := by
  ext v
  simp only [bookNativeWedgeRightOne,bookNativeOneWedge,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end Wedge

variable {E F P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B] {π : P→B}
variable {k : ℕ} {act : SmoothAction StockCircleModel Circle F P}
local notation "IP" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E)

/-- Exact literal section (π^*Ω)∧α used in p203:b006. -/
def actualNativePrincipalOddTop (π : P→B) (α : Form F P 1) (Ω : Form E B k) :
    Form F P (k+1) :=
  actualNativeWedgeRightOne (Form.pullback π Ω) α

theorem actual_native_principal_odd_top_eq_existing_tensor
    (α : Form F P 1) (Ω : Form E B k) (z : P) :
    actualNativePrincipalOddTop π α Ω z=bookNativePrincipalHorizontalTopTensor π α Ω z := rfl

theorem actual_native_principal_odd_top_smooth [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,F) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ B] (hπ : ContMDiff IP IB ∞ π)
    (α : Form F P 1) (hα : α.IsSmooth) (Ω : Form E B k) (hΩ : Ω.IsSmooth) :
    (actualNativePrincipalOddTop π α Ω).IsSmooth :=
  actual_native_wedge_right_one_smooth _ α (Ch27NativePullback.native_pullback_smooth π hπ Ω hΩ) hα

theorem actual_native_principal_odd_top_same_scalar
    (α : Form F P 1) (Ω₀ Ω : Form E B k) (r : B→ℝ)
    (hr : ∀ q, Ω q=r q • Ω₀ q) (z : P) :
    actualNativePrincipalOddTop π α Ω z=(r (π z)) • actualNativePrincipalOddTop π α Ω₀ z := by
  let D : F→L[ℝ]E := mfderiv IP IB π z
  let a := bookNativeOneTensorLinear (E:=F) (α z)
  change bookNativeWedgeRightOne ((show E [⋀^Fin k]→L[ℝ]ℝ from Ω (π z)).compContinuousLinearMap D) a=_
  have h0 : (show E [⋀^Fin k]→L[ℝ]ℝ from Ω (π z)) =
      (r (π z)) • (show E [⋀^Fin k]→L[ℝ]ℝ from Ω₀ (π z)) := hr (π z)
  rw [h0]
  have he : ((r (π z)) • (show E [⋀^Fin k]→L[ℝ]ℝ from Ω₀ (π z))).compContinuousLinearMap D =
      (r (π z)) • (show E [⋀^Fin k]→L[ℝ]ℝ from Ω₀ (π z)).compContinuousLinearMap D := by
    ext v
    rfl
  rw [he,book_native_wedge_right_one_smul]
  rfl

theorem actual_native_principal_odd_top_nonzero
    (A : BookNativeStockCircleAtlas (E:=E) π act)
    (hinv : ∀ g z,π (act.action g z)=π z)
    {m : ℕ} (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α)
    (Ω : Form E B (2*m)) (hΩ : ∀ q, Ω q ≠ 0) (z : P) :
    actualNativePrincipalOddTop π α Ω z ≠ 0 := by
  let q := π z
  obtain ⟨i,hi⟩ := A.cover.covers q
  let g := A.coord i z
  have hz : bookNativeTranslatedSection A i g q=z := A.coordRecovers i z hi
  intro h
  apply hΩ q
  apply ContinuousAlternatingMap.ext
  intro v
  have hc := book_native_principal_horizontal_top_tensor_coefficient A hinv i g q hi α hα Ω v
  rw [hz,← actual_native_principal_odd_top_eq_existing_tensor, h] at hc
  exact hc.symm

#print axioms actual_native_wedge_right_one_inChart
#print axioms actual_native_wedge_right_one_smooth
#print axioms book_native_wedge_right_one_smul
#print axioms actual_native_principal_odd_top_eq_existing_tensor
#print axioms actual_native_principal_odd_top_smooth
#print axioms actual_native_principal_odd_top_same_scalar
#print axioms actual_native_principal_odd_top_nonzero
end CannasHarness.Smooth.Ch30ActualPrincipalOdd

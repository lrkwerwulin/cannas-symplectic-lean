import CannasHarness.Chapter30ActualTorusSplitMomentChart
import CannasHarness.Chapter30ActualCouplingTorusPointPolynomial
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The positive top coefficient in the actual inverse product
chart is polynomial on each true moment ball. The actual smooth
chart inverse gives a derivative linear equivalence and keeps
the pure momentum-coordinate slots vertical. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IF" => 𝓘(ℝ,F)

def actualNativeLevelChartInvDerivativeEquiv
    (z₀ : Z) (y : F) (hy : y∈(chartAt F z₀).target) : F≃L[ℝ]F :=
  let c := chartAt F z₀
  let e : PartialDiffeomorph IF IF F Z ∞ :=
    ⟨c.symm.toPartialEquiv,c.open_target,c.open_source,contMDiffOn_chart_symm,contMDiffOn_chart⟩
  (e.isLocalDiffeomorphAt IF IF ∞ hy).mfderivToContinuousLinearEquiv (by simp)

theorem actual_native_level_chart_inv_derivative_equiv_eq
    (z₀ : Z) (y : F) (hy : y∈(chartAt F z₀).target) :
    (actualNativeLevelChartInvDerivativeEquiv z₀ y hy : F→L[ℝ]F)=
      mfderiv IF IF (chartAt F z₀).symm y := rfl

variable {I : Type*} [Fintype I] [FiniteDimensional ℝ F] {c : ℝ}
local notation "Y" => I→ℝ
local notation "H" => F×Y
local notation "IH" => 𝓘(ℝ,H)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB

/-- Native pointwise polynomial in actual split chart coordinates.
The determinant is from the literal full pullback, not a reduced
volume with an unverified comparison factor. -/
theorem book_actual_torus_model_split_chart_top_polynomial {n : ℕ}
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z₀ : Z) (y : F) (hy : y∈(chartAt F z₀).target)
    (b : Basis (PairIndex n) ℝ H) (J : Finset (PairIndex n)) (hJ : ∀ j∈J,(b j).1=0)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsNondegenerate) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let e := actualBookNativeSplitMomentChart (F:=F) VB z₀ t₀
    let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
    let W : Form H H 2 := Form.pullback e Ω
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-J.card ∧
      ∀ t : VB, Real.sqrt (LinearMap.BilinForm.toMatrix b
        (bookNativeCouplingTensorBilin (E:=H) (W (y,(t:Y))))).det=
        MvPolynomial.eval (t:Y) Q := by
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let e := actualBookNativeSplitMomentChart (F:=F) VB z₀ t₀
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let W : Form H H 2 := Form.pullback e Ω
  let z := (chartAt F z₀).symm y
  let L₀ := actualNativeLevelChartInvDerivativeEquiv (F:=F) z₀ y hy
  let L : H≃L[ℝ]H := L₀.prodCongr (ContinuousLinearEquiv.refl ℝ Y)
  let b' : Basis (PairIndex n) ℝ H := b.map L.toLinearEquiv
  have hV (j : PairIndex n) (hj : j∈J) : (b' j).1=0 := by
    rw [show b' j = L (b j) from Basis.map_apply _ _ _,ContinuousLinearEquiv.prodCongr_apply,hJ j hj,map_zero]
  obtain ⟨Q,hQ,hEq⟩ := book_actual_native_coupling_point_density_polynomial β α hα hc z b' J hV hΩ
  refine ⟨Q,hQ,?_⟩
  intro t
  let x : H := (y,(t:Y))
  have hx : x∈e.source := by rw [actual_book_native_split_chart_source]; exact ⟨hy,t.2⟩
  have hP : e x=(z,t) := by
    obtain ⟨h₁,h₂⟩ := actual_book_native_split_moment_chart_value VB z₀ t₀ x hx
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hL : (show H→L[ℝ]H from mfderiv IH IH e x)=(L : H→L[ℝ]H) := by
    rw [actual_book_native_split_moment_chart_jet VB z₀ t₀ x hx]
    rw [←actual_native_level_chart_inv_derivative_equiv_eq z₀ y hy]
    rfl
  have hMat : LinearMap.BilinForm.toMatrix b (bookNativeCouplingTensorBilin (E:=H) (W x))=
      LinearMap.BilinForm.toMatrix b' (bookNativeCouplingTensorBilin (E:=H) (Ω (z,t))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    rw [book_native_coupling_tensor_bilin_eval,book_native_coupling_tensor_bilin_eval]
    change Form.eval₂ W x (b i) (b j)=Form.eval₂ Ω (z,t) (b' i) (b' j)
    change Form.eval₂ (Form.pullback e Ω : Form H H 2) x (b i) (b j)=_
    rw [actual_native_form_eval₂_pullback,hL,hP]
    rfl
  change Real.sqrt (LinearMap.BilinForm.toMatrix b (bookNativeCouplingTensorBilin (E:=H) (W x))).det=_
  rw [hMat]
  exact hEq t

#print axioms actual_native_level_chart_inv_derivative_equiv_eq
#print axioms book_actual_torus_model_split_chart_top_polynomial
end CannasHarness.Smooth.Ch30BookCircle

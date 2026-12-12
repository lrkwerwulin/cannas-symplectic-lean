import CannasHarness.Chapter30ActualCouplingSplitChartDensity

/-! Explicit coefficient families in the actual inverse level
chart, with the literal smooth native chart forms (not
pointwise polynomial choices of unknown base regularity). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric TopologicalSpace
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] {c : ℝ}
local notation "Y" => I→ℝ
local notation "H" => F×Y
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB

omit [NormedSpace ℝ F] in
theorem actual_book_native_split_moment_chart_eq_canonical
    (z₀ : Z) (t₀ : VB) :
    actualBookNativeSplitMomentChart (F:=F) VB z₀ t₀=(chartAt H (z₀,t₀)).symm := by
  rw [prodChartedSpace_chartAt,OpenPartialHomeomorph.prod_symm,Opens.chartAt_eq,
    chartAt_self_eq,OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_refl]
  rfl

def bookNativeCouplingChartAffineBase (Ω : Form H N 2) (z₀ : Z) (t₀ : VB)
    (y : F) : LinearMap.BilinForm ℝ H :=
  bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,0))

def bookNativeCouplingChartAffineCurvature (α : I→Form F Z 1) (z₀ : Z)
    (y : F) (i : I) : LinearMap.BilinForm ℝ H :=
  bookNativeCouplingTensorBilin (E:=H) ((Form.inChart (Form.exteriorDerivative (α i)) z₀ y)
    |>.compContinuousLinearMap (ContinuousLinearMap.fst ℝ F Y))

variable [IsManifold 𝓘(ℝ,F) ∞ Z]

/-- Native inverse product-chart evaluation is the original
evaluation against the actual common block derivative. -/
theorem actual_book_native_coupling_chart_pullback_at
    (Ω : Form H N 2) (z₀ : Z) (t₀ t : VB) (y : F) (hy : y∈(chartAt F z₀).target) :
    let z := (chartAt F z₀).symm y
    let L : H→L[ℝ]H := (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm y).prodMap
      (ContinuousLinearMap.id ℝ Y)
    Form.inChart Ω (z₀,t₀) (y,(t:Y))=(Ω (z,t)).compContinuousLinearMap L := by
  let e := actualBookNativeSplitMomentChart (F:=F) VB z₀ t₀
  let x : H := (y,(t:Y))
  have hx : x∈e.source := by rw [actual_book_native_split_chart_source]; exact ⟨hy,t.2⟩
  have hp : e x=((chartAt F z₀).symm y,t) := by
    obtain ⟨h₁,h₂⟩ := actual_book_native_split_moment_chart_value VB z₀ t₀ x hx
    exact Prod.ext h₁ (Subtype.ext h₂)
  change (Form.pullback (chartAt H (z₀,t₀)).symm Ω : Form H H 2) x=_
  rw [← actual_book_native_split_moment_chart_eq_canonical z₀ t₀]
  change (Ω (e x)).compContinuousLinearMap (show H→L[ℝ]H from mfderiv IH IH e x)=_
  rw [actual_book_native_split_moment_chart_jet VB z₀ t₀ x hx,hp]

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_book_native_coupling_chart_curvature_apply
    (α : I→Form F Z 1) (z₀ : Z) (y : F) (i : I) (u v : H) :
    let z := (chartAt F z₀).symm y
    let L : H→L[ℝ]H := (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm y).prodMap
      (ContinuousLinearMap.id ℝ Y)
    bookNativeCouplingChartAffineCurvature α z₀ y i u v=bookVectorHorizontalCurvatureBilin α i z (L u) (L v) := by
  dsimp only
  rw [bookNativeCouplingChartAffineCurvature,book_native_coupling_tensor_bilin_eval,
    book_vector_horizontal_curvature_bilin_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let L : F→L[ℝ]F := mfderiv IF IF (chartAt F z₀).symm y
  let T : F [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative (α i) ((chartAt F z₀).symm y)
  change (T.compContinuousLinearMap L) (fun j : Fin 2 => (![u,v] j).1)=T ![L u.1,L v.1]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

variable [FiniteDimensional ℝ F]

theorem actual_book_native_coupling_chart_affine_bilin
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z₀ : Z) (y : F) (hy : y∈(chartAt F z₀).target) (t : VB) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
    bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(t:Y)))=
      bookVectorAffineBilin (bookNativeCouplingChartAffineBase Ω z₀ t₀ y)
        (bookNativeCouplingChartAffineCurvature α z₀ y) (t:Y) := by
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let z := (chartAt F z₀).symm y
  let L : H→L[ℝ]H := (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm y).prodMap
    (ContinuousLinearMap.id ℝ Y)
  have hEval (s : VB) (u v : H) :
      bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(s:Y))) u v=
        bookNativeCouplingTensorBilin (E:=H) (Ω (z,s)) (L u) (L v) := by
    rw [actual_book_native_coupling_chart_pullback_at Ω z₀ t₀ s y hy]
    rw [book_native_coupling_tensor_bilin_eval,book_native_coupling_tensor_bilin_eval,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change bookNativeCouplingTensorBilin (E:=H) (Form.inChart Ω (z₀,t₀) (y,(t:Y))) u v=
    bookVectorAffineBilin _ _ _ u v
  rw [hEval,book_actual_model_bilin_affine β α hα hc z t]
  simp only [bookVectorAffineBilin,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hB : bookNativeCouplingChartAffineBase Ω z₀ t₀ y u v=
      bookNativeCouplingTensorBilin (E:=H) (Ω (z,t₀)) (L u) (L v) := hEval t₀ u v
  rw [hB]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_book_native_coupling_chart_curvature_apply]

#print axioms actual_book_native_split_moment_chart_eq_canonical
#print axioms actual_book_native_coupling_chart_pullback_at
#print axioms actual_book_native_coupling_chart_affine_bilin
end CannasHarness.Smooth.Ch30BookCircle

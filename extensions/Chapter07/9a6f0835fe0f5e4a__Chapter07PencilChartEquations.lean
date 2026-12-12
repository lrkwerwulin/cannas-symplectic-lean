import CannasHarness.Chapter07NativeTwoFormVariation

/-! Actual atlas identities for the original cohomologous affine pencil.
No derivative, contraction or closedness equation is added as a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07PencilChartEquations
open Ch16BanyagaPencil Ch07PencilMoserField Ch07TwoFormVariation
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch10GrayMoserFieldsRepair
open Ch10GrayCoordinateVariationRepair Ch10GrayFlowCoordinateRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

def chartField (V : ℝ → (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (p : M) (q : ℝ × E) : E :=
  chartDerivative p ((chartAt E p).symm q.2) (V q.1 ((chartAt E p).symm q.2))

def chartPencil (w₀ w₁ : SymplecticForm E M) (p : M) (q : ℝ × E) :=
  (pencil w₀ w₁ q.1).inChart p q.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartTwoForm_eval (w : Form E M 2) (p : M) (y u v : E) :
    twoToBilin (w.inChart p y) u v =
      Form.eval₂ w ((chartAt E p).symm y)
        (chartInverseDerivative p y u) (chartInverseDerivative p y v) := by
  rw [twoToBilin_apply]
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w ((chartAt E p).symm y)
  change (W.compContinuousLinearMap (chartInverseDerivative p y)) ![u,v] = W ![_,_]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
theorem chartField_inverse (V : ℝ → (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (p : M) (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) :
    chartInverseDerivative p y (chartField V p (t,y)) =
      V t ((chartAt E p).symm y) := by
  have H := chartDerivative_left_inv p ((chartAt E p).map_target hy)
    (V t ((chartAt E p).symm y))
  rw [(chartAt E p).right_inv hy] at H
  exact H

theorem native_contraction_in_chart (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (p : M) (t : ℝ) (ht : t∈timeInterval)
    {y : E} (hy : y∈(chartAt E p).target) (v : E) :
    twoToBilin (chartPencil w₀ w₁ p (t,y))
      (chartField (nativeField w₀ w₁ hW α) p (t,y)) v = chartCovector α p y v := by
  rw [chartPencil,chartTwoForm_eval,chartField_inverse _ p t hy,chartCovector_eval]
  exact nativeField_contraction w₀ w₁ hW α t ht _ _

theorem chartPencil_closed (w₀ w₁ : SymplecticForm E M) (p : M) (t : ℝ)
    {y : E} (hy : y∈(chartAt E p).target) :
    extDeriv (fun z : E => chartPencil w₀ w₁ p (t,z)) y = 0 := by
  have H := pencil_closed w₀ w₁ t p y hy
  unfold extDerivWithin at H
  rw [fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy)] at H
  exact H

theorem chartPencil_joint_smooth (w₀ w₁ : SymplecticForm E M) (p : M) :
    ContDiffOn ℝ ∞ (chartPencil w₀ w₁ p) (timeInterval ×ˢ (chartAt E p).target) :=
  pencil_joint_smooth w₀ w₁ timeInterval p

theorem chartPencil_time (w₀ w₁ : SymplecticForm E M) (p : M)
    (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) (a b : E) :
    fderiv ℝ (fun q : ℝ × E => twoToBilin (chartPencil w₀ w₁ p q)) (t,y) (1,0) a b =
      twoToBilin (w₁.form.inChart p y) a b-twoToBilin (w₀.form.inChart p y) a b := by
  let A := chartPencil w₀ w₁ p
  let B := fun q : ℝ × E => twoToBilin (A q)
  have hN : (Set.univ : Set ℝ) ×ˢ (chartAt E p).target∈𝓝 (t,y) :=
    (isOpen_univ.prod (chartAt E p).open_target).mem_nhds ⟨mem_univ _,hy⟩
  have hA : DifferentiableAt ℝ A (t,y) :=
    ((pencil_joint_smooth w₀ w₁ Set.univ p).contDiffAt hN).differentiableAt (by simp)
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,y)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (twoToBilin (F := E))
  have hB : DifferentiableAt ℝ B (t,y) :=
    (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (G := E →L[ℝ] E →L[ℝ] ℝ) (t,y) hT hA.hasFDerivAt).differentiableAt
  have hG : HasDerivAt (fun s : ℝ => (s,y)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have H := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × E)
    (E := E →L[ℝ] E →L[ℝ] ℝ) t hB.hasFDerivAt hG
  have H₀ : HasDerivAt (fun s : ℝ =>
      (1-s) • w₀.form.inChart p y+s • w₁.form.inChart p y)
      (w₁.form.inChart p y-w₀.form.inChart p y) t := by
    have h0 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const (w₀.form.inChart p y)
    have h1 := (hasDerivAt_id t).smul_const (w₁.form.inChart p y)
    apply (h0.add h1).congr_deriv
    simp only [zero_sub,one_smul,neg_smul]
    abel
  have hT₁ : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E))
      ((1-t) • w₀.form.inChart p y+t • w₁.form.inChart p y) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (twoToBilin (F := E))
  have H₁ := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) t hT₁ H₀
  have he : (fun s : ℝ => B (s,y)) =
      (fun s : ℝ => twoToBilin ((1-s) • w₀.form.inChart p y+s • w₁.form.inChart p y)) := by
    funext s
    exact congrArg twoToBilin (pencil_inChart w₀ w₁ s p y)
  change HasDerivAt (fun s : ℝ => twoToBilin ((1-s) • w₀.form.inChart p y+s • w₁.form.inChart p y))
    (twoToBilin (w₁.form.inChart p y-w₀.form.inChart p y)) t at H₁
  rw [←he] at H₁
  have hh := H.unique H₁
  have hh' := congrArg (fun C : E →L[ℝ] E →L[ℝ] ℝ => C a b) hh
  simpa only [map_sub,sub_apply] using hh'

/-- In the archive's exact cohomology convention, the Moser primitive
for the time derivative is NEGATIVE the supplied difference primitive. -/
theorem chartPencil_time_exact (w₀ w₁ : SymplecticForm E M)
    (α : Form E M 1) (hα : α.IsSmooth)
    (hExact : Form.IsExteriorDerivative (w₀.form-w₁.form) α)
    (p : M) (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) (a b : E) :
    fderiv ℝ (fun q : ℝ × E => twoToBilin (chartPencil w₀ w₁ p q)) (t,y) (1,0) a b =
      fderiv ℝ (fun z => -chartCovector α p z) y a b -
        fderiv ℝ (fun z => -chartCovector α p z) y b a := by
  have hD : DifferentiableAt ℝ (α.inChart p) y :=
    ((hα p).contDiffAt ((chartAt E p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have hC : DifferentiableAt ℝ (chartCovector α p) y :=
    (unbundleOne (E := E)).differentiableAt.comp y hD
  have hNeg : fderiv ℝ (fun z => -chartCovector α p z) y = -fderiv ℝ (chartCovector α p) y :=
    hC.hasFDerivAt.neg.fderiv
  have H := dCoordinate_unbundleOne_eq_extDeriv (α.inChart p) hD a b
  have hE := hExact p y hy
  unfold extDerivWithin at hE
  rw [fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy)] at hE
  have he := congrArg (fun C : E [⋀^Fin 2]→L[ℝ] ℝ => C ![a,b]) hE
  have hin : (w₀.form-w₁.form).inChart p y = w₀.form.inChart p y-w₁.form.inChart p y := by
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  rw [hin] at he
  rw [chartPencil_time w₀ w₁ p t hy a b, hNeg]
  rw [neg_apply,neg_apply,
    neg_apply,neg_apply]
  rw [twoToBilin_apply,twoToBilin_apply]
  change fderiv ℝ (chartCovector α p) y a b-fderiv ℝ (chartCovector α p) y b a =
    extDeriv (α.inChart p) y ![a,b] at H
  change w₀.form.inChart p y ![a,b]-w₁.form.inChart p y ![a,b] =
    extDeriv (α.inChart p) y ![a,b] at he
  linarith

#print axioms native_contraction_in_chart
#print axioms chartPencil_time_exact
end CannasHarness.Smooth.Ch07PencilChartEquations

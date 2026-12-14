import CannasHarness.Chapter30MarkedActualNativeVerticalRebase

/-! Recenter the actual two-chart comparison at any point of its
original source. Use the genuine new differential kernel as model,
preserve the exact ambient chart domains, and normalize the physical
derivative there. There is no choice of a second chart to supply. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

section Postcompose
variable {V K L : Type} [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]

/-- Change the model coordinates by a total homeomorphism. -/
def markedActualPostcomposeChart (a : OpenPartialHomeomorph V K) (r : K ≃ₜ L) :
    OpenPartialHomeomorph V L :=
  a.trans r.toOpenPartialHomeomorph

theorem marked_actual_postcompose_chart_source
    (a : OpenPartialHomeomorph V K) (r : K ≃ₜ L) :
    (markedActualPostcomposeChart a r).source = a.source := by
  change (a.trans r.toOpenPartialHomeomorph).source = a.source
  rw [OpenPartialHomeomorph.trans_source]
  simp

theorem marked_actual_postcompose_chart_target
    (a : OpenPartialHomeomorph V K) (r : K ≃ₜ L) :
    (markedActualPostcomposeChart a r).target = r '' a.target := by
  change (a.trans r.toOpenPartialHomeomorph).target = r '' a.target
  rw [OpenPartialHomeomorph.trans_target'']
  simp

theorem marked_actual_postcompose_chart_value
    (a : OpenPartialHomeomorph V K) (r : K ≃ₜ L) (x : V) :
    markedActualPostcomposeChart a r x = r (a x) :=
  rfl

theorem marked_actual_postcompose_chart_inverse_value
    (a : OpenPartialHomeomorph V K) (r : K ≃ₜ L) (x : L) :
    (markedActualPostcomposeChart a r).symm x = a.symm (r.symm x) :=
  rfl

end Postcompose

section Pair
variable {X Y F K L : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c : F} {q : X}
variable {a : OpenPartialHomeomorph X (F × K)} {b : OpenPartialHomeomorph Y (F × K)}

/-- The same explicit affine coordinate change works on both original
ambient sides. The moment equality and actual e-comparison remain
on exactly the same physical chart opens. -/
theorem marked_actual_rebase_moment_chart_pair
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source)
    (Q : K ≃L[ℝ] L) :
    let r := markedActualCenteredProductHomeomorph Q (a q)
    let a' := markedActualPostcomposeChart a r
    let b' := markedActualPostcomposeChart b r
    MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a' b' ∧
      a'.source = a.source ∧ b'.source = b.source ∧
      a'.target = r '' a.target ∧ b'.target = r '' b.target ∧
      q ∈ a'.source ∧ e q ∈ b'.source ∧ a' q = (0,0) ∧ b' (e q) = (0,0) := by
  let r := markedActualCenteredProductHomeomorph Q (a q)
  let a' := markedActualPostcomposeChart a r
  let b' := markedActualPostcomposeChart b r
  have hAS : a'.source = a.source := marked_actual_postcompose_chart_source a r
  have hBS : b'.source = b.source := marked_actual_postcompose_chart_source b r
  have hAT : a'.target = r '' a.target := marked_actual_postcompose_chart_target a r
  have hBT : b'.target = r '' b.target := marked_actual_postcompose_chart_target b r
  have hqA : q ∈ a'.source := hAS.symm ▸ hq
  have hqB : e q ∈ b'.source := by
    rw [hBS,C.actualSourceImage]
    exact mem_image_of_mem e hq
  have hc : μ₀ q = c+(a q).1 := C.sourceMomentCoordinate q hq
  have hbq : b (e q) = a q := C.sourceComparisonCoordinate q hq
  have hr := marked_actual_centered_product_smooth Q (a q)
  have haF : ContDiffOn ℝ ∞ a' a'.source := by
    rw [hAS]
    exact hr.1.comp_contDiffOn C.sourceChartSmooth
  have hbF : ContDiffOn ℝ ∞ b' b'.source := by
    rw [hBS]
    exact hr.1.comp_contDiffOn C.targetChartSmooth
  have haI : ContDiffOn ℝ ∞ a'.symm a'.target := by
    rw [hAT]
    apply C.sourceChartInverseSmooth.comp hr.2.contDiffOn
    rintro _ ⟨z,hz,rfl⟩
    rw [r.symm_apply_apply]
    exact hz
  have hbI : ContDiffOn ℝ ∞ b'.symm b'.target := by
    rw [hBT]
    apply C.targetChartInverseSmooth.comp hr.2.contDiffOn
    rintro _ ⟨z,hz,rfl⟩
    rw [r.symm_apply_apply]
    exact hz
  have hE : ∀ y ∈ a'.source, b' (e y) = a' y := by
    intro y hy
    exact congrArg r (C.sourceComparisonCoordinate y (hAS ▸ hy))
  have hE' : (b'.symm : F × L → Y) = e ∘ a'.symm :=
    funext fun z => congrFun C.inverseChartComparison (r.symm z)
  have haM (y : X) (hy : y ∈ a'.source) : μ₀ y = μ₀ q+(a' y).1 := by
    change μ₀ y = μ₀ q+((a y).1-(a q).1)
    rw [C.sourceMomentCoordinate y (hAS ▸ hy),hc]
    abel
  have hbM (y : Y) (hy : y ∈ b'.source) : μ₁ y = μ₀ q+(b' y).1 := by
    change μ₁ y = μ₀ q+((b y).1-(a q).1)
    rw [C.targetMomentCoordinate y (hBS ▸ hy),hc]
    abel
  have hZero : a' q = (0,0) := by
    change ((a q).1-(a q).1,Q ((a q).2-(a q).2)) = (0,0)
    simp
  have hZero' : b' (e q) = (0,0) := (hE q hqA).trans hZero
  have hPair : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a' b' :=
    ⟨fun _ hz => C.sourceIn (hAS ▸ hz),
      hBS.trans (C.actualSourceImage.trans (congrArg (fun U : Set X => e '' U) hAS.symm)),
      hBT.trans ((congrArg (fun U : Set (F × K) => r '' U) C.sameChartTarget).trans hAT.symm),
      haF,haI,hbF,hbI,haM,hbM,hE,hE'⟩
  exact ⟨hPair,hAS,hBS,hAT,hBT,hqA,hqB,hZero,hZero'⟩

/-- The actual base change into the literal new derivative kernel,
selected deterministically from the original chart and the point. -/
def markedActualChartKernelRebase
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    K ≃L[ℝ] (fderiv ℝ μ₀ q).toLinearMap.ker :=
  markedActualNativeVerticalEquiv (fderiv ℝ μ₀ q) (fderiv ℝ a q) (fderiv ℝ a.symm (a q))
    (marked_actual_product_chart_jet_at a μ₀ c C.sourceMomentCoordinate
      C.sourceChartSmooth C.sourceChartInverseSmooth hq)

/-- On the exact original chart windows, construct a second centered
pair with the literal actual kernel at q. In its derivative the
vertical vector k becomes (0,k), and the chart right lift of w
becomes (w,0). No second chart or second rank premise is supplied. -/
theorem marked_actual_native_kernel_recenter_pair_at
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    let D := fderiv ℝ μ₀ q
    let Q := markedActualChartKernelRebase C hq
    let r := markedActualCenteredProductHomeomorph Q (a q)
    let a' := markedActualPostcomposeChart a r
    let b' := markedActualPostcomposeChart b r
    MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a' b' ∧
      a'.source = a.source ∧ b'.source = b.source ∧
      a'.target = r '' a.target ∧ b'.target = r '' b.target ∧
      q ∈ a'.source ∧ e q ∈ b'.source ∧ a' q = (0,0) ∧ b' (e q) = (0,0) ∧
      D.comp (markedActualChartMomentRightInverse a q) = ContinuousLinearMap.id ℝ F ∧
      (∀ k : D.toLinearMap.ker, fderiv ℝ a' q (k : X) = (0,k)) ∧
      ∀ w : F, fderiv ℝ a' q (markedActualChartMomentRightInverse a q w) = (w,0) := by
  let D := fderiv ℝ μ₀ q
  let J := fderiv ℝ a q
  let I := fderiv ℝ a.symm (a q)
  let jet := marked_actual_product_chart_jet_at a μ₀ c C.sourceMomentCoordinate
    C.sourceChartSmooth C.sourceChartInverseSmooth hq
  let Q := markedActualChartKernelRebase C hq
  let r := markedActualCenteredProductHomeomorph Q (a q)
  let a' := markedActualPostcomposeChart a r
  obtain ⟨C',hs,hs',ht,ht',hp,hp',hz,hz'⟩ := marked_actual_rebase_moment_chart_pair C hq Q
  have hR := marked_actual_chart_moment_right_inverse a μ₀ c C.sourceMomentCoordinate
    C.sourceChartSmooth C.sourceChartInverseSmooth hq
  have hA : HasFDerivAt a J q :=
    (((C.sourceChartSmooth _ hq).contDiffAt (a.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  let A := ((ContinuousLinearEquiv.refl ℝ F).prodCongr Q).toContinuousLinearMap
  have hD : fderiv ℝ a' q = A.comp J :=
    ((marked_actual_centered_product_hasFDerivAt Q (a q) (a q)).comp q hA).fderiv
  refine ⟨C',hs,hs',ht,ht',hp,hp',hz,hz',hR,?_,?_⟩
  · intro k
    have hk₀ : (J (k : X)).1 = 0 :=
      (congrArg (fun M : X →L[ℝ] F => M (k : X)) jet.momentOnForward).symm.trans k.property
    have hk₁ : Q.symm k = (J (k : X)).2 :=
      marked_actual_native_vertical_equiv_inverse_value D J I jet k
    change fderiv ℝ a' q (k : X) = (0,k)
    rw [hD]
    change ((J (k : X)).1,Q (J (k : X)).2) = (0,k)
    exact Prod.ext hk₀ ((congrArg Q hk₁.symm).trans (Q.apply_symm_apply k))
  · intro w
    change fderiv ℝ a' q (I (w,0)) = (w,0)
    have hj : J (I (w,0)) = (w,0) :=
      congrArg (fun M : (F × K) →L[ℝ] (F × K) => M (w,0)) jet.forwardAfterInverse
    rw [hD,ContinuousLinearMap.comp_apply,hj]
    change (w,Q 0) = (w,0)
    exact Prod.ext rfl (map_zero Q)

end Pair

end Cannas.ActualCoisotropicAffine

import CannasHarness.CodexAIGCChapter20BundleLegendreChart

/-! # The block derivative of the chart Legendre map
Cannas da Silva §20.3, PDF 131:b001–b002, derivative component
of the inverse regularity argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch20Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "D" => (E →L[ℝ] ℝ)

private def horizontal : E →L[ℝ] E × E :=
  (ContinuousLinearMap.id ℝ E).prod 0

private def vertical : E →L[ℝ] E × E :=
  (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)

def chartMomentum (F : TangentBundle I M → ℝ) (p : M) (z : E × E) : D :=
  (chartLegendre F p z).2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual chart momentum derivative in the vertical direction is
the second derivative of the chart Lagrangian in its velocity variable. -/
theorem chartMomentum_derivative_vertical (F : TangentBundle I M → ℝ)
    (p : M) (z : E × E) (h : DifferentiableAt ℝ (chartMomentum F p) z) :
    (fderiv ℝ (chartMomentum F p) z).comp vertical =
      fderiv ℝ (fun v : E ↦ fderiv ℝ (fun w : E ↦ Variation.Ch19.chartLagrangian F p (z.1, w)) v) z.2 := by
  have ha : HasFDerivAt (fun v : E ↦ (z.1, v)) (vertical (E := E)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact ((h.hasFDerivAt.comp z.2 ha).fderiv).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact block form of the derivative, at a point where the joint
smoothness from V136 implies differentiability. -/
theorem chartLegendre_derivative_blocks (F : TangentBundle I M → ℝ)
    (p : M) (z u : E × E) (h : DifferentiableAt ℝ (chartMomentum F p) z) :
    fderiv ℝ (chartLegendre F p) z u =
      (u.1, (fderiv ℝ (chartMomentum F p) z).comp horizontal u.1 +
        fderiv ℝ
          (fun v : E ↦ fderiv ℝ (fun w : E ↦ Variation.Ch19.chartLagrangian F p (z.1, w)) v)
            z.2 u.2) := by
  let A := fderiv ℝ (chartMomentum F p) z
  have hD := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv
  change fderiv ℝ (chartLegendre F p) z =
    (ContinuousLinearMap.fst ℝ E E).prod A at hD
  rw [hD, ← chartMomentum_derivative_vertical F p z h]
  change (u.1, A u) = (u.1, A (horizontal u.1) + A (vertical u.2))
  have hu : horizontal u.1 + vertical u.2 = u := by
    rcases u with ⟨u₁,u₂⟩
    simp [horizontal, vertical]
  rw [← map_add, hu]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- An invertible actual vertical Hessian gives an invertible joint
derivative, including the nonzero mixed position block. -/
theorem chartLegendre_derivative_bijective (F : TangentBundle I M → ℝ)
    (p : M) (z : E × E) (h : DifferentiableAt ℝ (chartMomentum F p) z)
    (hB : Function.Bijective (fderiv ℝ
      (fun v : E ↦ fderiv ℝ (fun w : E ↦ Variation.Ch19.chartLagrangian F p (z.1, w)) v)
        z.2)) :
    Function.Bijective (fderiv ℝ (chartLegendre F p) z) := by
  let A := (fderiv ℝ (chartMomentum F p) z).comp horizontal
  let B := fderiv ℝ
    (fun v : E ↦ fderiv ℝ (fun w : E ↦ Variation.Ch19.chartLagrangian F p (z.1, w)) v) z.2
  have hg (u : E × E) : fderiv ℝ (chartLegendre F p) z u = (u.1, A u.1 + B u.2) :=
    chartLegendre_derivative_blocks F p z u h
  constructor
  · intro u v huv
    rw [hg, hg] at huv
    have h₁ := congrArg Prod.fst huv
    have h₂ : A u.1 + B u.2 = A v.1 + B v.2 := congrArg Prod.snd huv
    change u.1 = v.1 at h₁
    rw [h₁] at h₂
    exact Prod.ext h₁ (hB.1 (add_left_cancel h₂))
  · intro w
    obtain ⟨v, hv⟩ := hB.2 (w.2 - A w.1)
    refine ⟨(w.1,v), ?_⟩
    rw [hg]
    change (w.1, A w.1 + B v) = w
    exact Prod.ext rfl (by rw [hv, add_comm, sub_add_cancel])

/-- At an actual chart target point the book's positive fiber Hessian
forces the vertical chart Hessian to be bijective. -/
theorem chartVerticalHessian_bijective [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ) (p : M) (z : E × E)
    (hz : z.1 ∈ (chartAt E p).target)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q)) :
    Function.Bijective (fderiv ℝ
      (fun v : E ↦ fderiv ℝ (fun w : E ↦ Variation.Ch19.chartLagrangian F p (z.1, w)) v)
        z.2) := by
  let e := chartAt E p
  let B : E →L[ℝ] E := mfderiv I I e.symm z.1
  let f := fiberLagrangian F (e.symm z.1)
  have hB : Function.Injective B := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (x := p)
      (show z.1 ∈ (extChartAt I p).target from by
        simpa [extChartAt_target, modelWithCornersSelf_coe_symm] using hz)
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      mfderivWithin_univ] at h
    intro u v huv
    have hu := congrArg (fun A : E →L[ℝ] E ↦ A u) h
    have hv := congrArg (fun A : E →L[ℝ] E ↦ A v) h
    change mfderiv I I e (e.symm z.1) (B u) = u at hu
    change mfderiv I I e (e.symm z.1) (B v) = v at hv
    rw [huv] at hu
    exact hu.symm.trans hv
  have hf : Legendre.HessianPositive f := hfiber _
  let R : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip B
  have hfirst : fderiv ℝ (f ∘ B) = fun v ↦ R (fderiv ℝ f (B v)) := by
    funext v
    exact (((hf.1.differentiable (by simp) (B v)).hasFDerivAt).comp v B.hasFDerivAt).fderiv
  have hn : (1 : ℕ∞ω) + 1 ≤ ∞ := by norm_num; exact WithTop.coe_le_coe.mpr le_top
  have hdiff := (hf.1.fderiv_right hn).differentiable one_ne_zero (B z.2)
  have hd := (R.hasFDerivAt.comp z.2 (hdiff.hasFDerivAt.comp z.2 B.hasFDerivAt)).fderiv
  change Function.Bijective (fderiv ℝ (fderiv ℝ (f ∘ B)) z.2)
  rw [hfirst]
  change fderiv ℝ (fun v ↦ R (fderiv ℝ f (B v))) z.2 = _ at hd
  rw [hd]
  let A := R.comp ((fderiv ℝ (fderiv ℝ f) (B z.2)).comp B)
  change Function.Bijective A
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hvne
    have hpos := hf.2 (B z.2) (B v) (fun hzero ↦ hvne (hB (hzero.trans B.map_zero.symm)))
    have hzero := congrArg (fun ell : E →L[ℝ] ℝ ↦ ell v)
      (show A v = 0 from hv)
    change fderiv ℝ (fderiv ℝ f) (B z.2) (B v) (B v) = 0 at hzero
    exact hpos.ne' hzero
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (show Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) from LinearMap.toContinuousLinearMap).finrank_eq
  exact (A.toLinearMap.linearEquivOfInjective hinj hdim).bijective

/-- Under the original Hessian hypothesis, the chart Legendre map has
a genuine local smooth inverse at every point of the chart target. -/
theorem chartLegendre_hasLocalSmoothInverse [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ)
    (hF : ContMDiff (I : ModelWithCorners ℝ E E).tangent 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    (p : M) (z : E × E) (hz : z.1 ∈ (chartAt E p).target) :
    ∃ e : OpenPartialHomeomorph (E × E) (CotangentModel E),
      z ∈ e.source ∧ (e : E × E → CotangentModel E) = chartLegendre F p ∧
      ContDiffAt ℝ ∞ e.symm (chartLegendre F p z) := by
  let U := (chartAt E p).target ×ˢ (univ : Set E)
  have ho : IsOpen U := (chartAt E p).open_target.prod isOpen_univ
  have hm : z ∈ U := ⟨hz, mem_univ _⟩
  have hs := (chartLegendre_contDiffOn F hF p z hm).contDiffAt (ho.mem_nhds hm)
  have hmoment : DifferentiableAt ℝ (chartMomentum F p) z :=
    differentiable_snd.differentiableAt.comp z (hs.differentiableAt (by simp))
  have hbij := chartLegendre_derivative_bijective F p z hmoment
    (chartVerticalHessian_bijective F p z hz hfiber)
  let A := ((LinearEquiv.ofBijective
    (fderiv ℝ (chartLegendre F p) z).toLinearMap hbij).toContinuousLinearEquiv)
  have hA : HasFDerivAt (chartLegendre F p) (A : (E × E) →L[ℝ] CotangentModel E) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hs.toOpenPartialHomeomorph _ hA hne,
    hs.mem_toOpenPartialHomeomorph_source hA hne, rfl, hs.to_localInverse hA hne⟩

#print axioms chartLegendre_hasLocalSmoothInverse
#print axioms chartVerticalHessian_bijective
#print axioms chartLegendre_derivative_bijective
#print axioms chartMomentum_derivative_vertical
#print axioms chartLegendre_derivative_blocks
end CannasHarness.Smooth.Ch20Bundle

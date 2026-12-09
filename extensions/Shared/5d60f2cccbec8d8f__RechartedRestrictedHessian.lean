import CannasHarness.ActualNormalDescent
import CannasHarness.ActualPartialChartHessian

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch27RechartedRestrictedHessian

open Ch27ActualNormalDescent Ch27ActualPartialChartHessian

variable {K N W : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Actual Hessian of a C² function restricted to the linear level via its
continuous linear inclusion; no auxiliary critical point assumption is needed. -/
theorem hessian_linear_restriction {V U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (g : V → ℝ) (j : U →L[ℝ] V) (hg : ContDiffAt ℝ 2 g 0) (u v : U) :
    fderiv ℝ (fderiv ℝ (g ∘ j)) 0 u v =
      fderiv ℝ (fderiv ℝ g) 0 (j u) (j v) := by
  let A : (V →L[ℝ] ℝ) →L[ℝ] U →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ U V ℝ).flip j
  have hA (q : V →L[ℝ] ℝ) : A q = q.comp j := rfl
  have hj0 : j (0 : U) = 0 := map_zero j
  have ht : Tendsto j (𝓝 (0 : U)) (𝓝 (0 : V)) := by
    have h : Tendsto j (𝓝 (0 : U)) (𝓝 (j (0 : U))) := j.continuous.continuousAt
    simpa only [hj0] using h
  have he : fderiv ℝ (g ∘ j) =ᶠ[𝓝 (0 : U)] fun x ↦ A (fderiv ℝ g (j x)) := by
    have hnear : ∀ᶠ y in 𝓝 (0 : V), DifferentiableAt ℝ g y :=
      (hg.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
    filter_upwards [ht.eventually hnear] with x hx
    rw [hA, fderiv_comp x hx j.differentiableAt, j.fderiv]
  have h₂ : DifferentiableAt ℝ (fderiv ℝ g) (j (0 : U)) := by
    rw [hj0]
    exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hr := A.hasFDerivAt.comp (0 : U)
    (h₂.hasFDerivAt.comp (0 : U) j.hasFDerivAt)
  rw [he.fderiv_eq]
  change fderiv ℝ (A ∘ fderiv ℝ g ∘ j) 0 u v = _
  rw [hr.fderiv]
  change (A (fderiv ℝ (fderiv ℝ g) (j (0 : U)) (j u))) v = _
  rw [hA, hj0]
  rfl

/-- The concrete fixed-level restriction has the unique normal Hessian already
obtained in the original chart. The restriction is a function on the actual
derivative kernel, not an abstract bilinear-form replacement for that function. -/
theorem actual_recharted_level_hessian
    (f : K × N → W) (h : K × N → ℝ) (U : Set (K × N)) (crit : K × N → Prop)
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U)
    (hd : HasNormalDescent f h) (hc : HasPartialLevelC2Hessian f h U crit) :
    let S := (fderiv ℝ f 0).ker
    ∃ e : OpenPartialHomeomorph (K × N) (K × N),
      e.source ⊆ U ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ (K × N)) 0 ∧
      (∀ y ∈ e.source, (f y = f 0 ↔ e y ∈ S) ∧
        (e y).2 = y.2 ∧ ((e y).2 = 0 ↔ crit y)) ∧
      let g : S → ℝ := h ∘ e.symm ∘ S.subtypeL
      let pullback := fun B : N →L[ℝ] N →L[ℝ] ℝ ↦ ∀ v w : S,
        B v.val.2 w.val.2 = fderiv ℝ (fderiv ℝ g) 0 v w
      ContDiffAt ℝ 2 g 0 ∧ Surjective (fun v : S ↦ v.val.2) ∧
      (∃! B, pullback B) ∧
      ∀ B, pullback B →
        (∀ x y : N, B x y = fderiv ℝ (fderiv ℝ h) 0 (0,x) (0,y)) ∧
        (∀ x y : N, B x y = B y x) ∧ Function.Injective B := by
  obtain ⟨e,hes,he,he0,hfe,hie,hde,hl,hhess⟩ := hc
  refine ⟨e,hes,he,he0,hfe,hie,hde,hl,?_⟩
  let S := (fderiv ℝ f 0).ker
  let H : K × N → ℝ := h ∘ e.symm
  let g : S → ℝ := H ∘ S.subtypeL
  have ht : (0 : K × N) ∈ e.target := he0 ▸ e.map_source he
  have hH : ContDiffAt ℝ 2 H (0 : K × N) := by
    exact (hh.contDiffAt (hU.mem_nhds (hes (e.map_target ht)))).comp 0
      (hie.contDiffAt (e.open_target.mem_nhds ht))
  have hg : ContDiffAt ℝ 2 g (0 : S) := by
    have heq : S.subtypeL 0 = 0 := map_zero _
    exact (heq.symm ▸ hH : ContDiffAt ℝ 2 H (S.subtypeL 0)).comp 0 S.subtypeL.contDiff.contDiffAt
  have hh' (v w : S) : fderiv ℝ (fderiv ℝ g) 0 v w =
      fderiv ℝ (fderiv ℝ h) 0 v.val w.val :=
    (hessian_linear_restriction H S.subtypeL hH v w).trans (hhess v.val w.val)
  refine ⟨hg, ?_⟩
  have hgH : fderiv ℝ (fderiv ℝ g) 0 =
      (fderiv ℝ (fderiv ℝ h) 0).bilinearComp S.subtypeL S.subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact hh' v w
  change Surjective (fun v : S ↦ v.val.2) ∧
    (∃! B : N →L[ℝ] N →L[ℝ] ℝ, ∀ v w : S,
      B v.val.2 w.val.2 = fderiv ℝ (fderiv ℝ g) 0 v w) ∧
    ∀ B : N →L[ℝ] N →L[ℝ] ℝ,
      (∀ v w : S, B v.val.2 w.val.2 = fderiv ℝ (fderiv ℝ g) 0 v w) →
      (∀ x y : N, B x y = fderiv ℝ (fderiv ℝ h) 0 (0,x) (0,y)) ∧
      (∀ x y : N, B x y = B y x) ∧ Function.Injective B
  rw [hgH]
  exact hd

end CannasHarness.Smooth.Ch27RechartedRestrictedHessian

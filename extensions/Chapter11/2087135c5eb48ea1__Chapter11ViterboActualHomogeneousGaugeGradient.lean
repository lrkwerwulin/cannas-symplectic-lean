import CannasHarness.Chapter11ViterboActualSphereGaugeRadialDerivative
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Derive the true global derivative of the actual squared radial
gauge (including at the origin) and exact positive homogeneity of its
Riesz gradient, without assuming the gauge is twice smooth at zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
open Set Function Filter Topology Metric Module Asymptotics
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualHomogeneousGaugeGradient
open Ch11ViterboActualSphereGauge Ch11ViterboActualSphereGaugeRadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "S" => Metric.sphere (0:E) 1

variable {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

theorem actual_viterbo_radius_has_uniform_positive_lower_bound (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) : ∃ a : ℝ,0<a ∧ ∀p,a≤r p := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨a,ha,haL⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_forall_le'
    hR.continuous.continuousOn (a:=(0:ℝ)) (fun p _=>hr p)
  exact ⟨a,ha,fun p=>haL p (mem_univ p)⟩

theorem actual_viterbo_gauge_has_zero_derivative_at_origin (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) :
    HasFDerivAt (actualViterboSphereGauge r) (0:E→L[ℝ]ℝ) 0 := by
  obtain ⟨a,ha,haL⟩ := actual_viterbo_radius_has_uniform_positive_lower_bound r hr hR
  let g := actualViterboSphereGauge r
  have hZero : g 0=0 := by simp [g,actualViterboSphereGauge]
  have hB : g =O[𝓝 (0:E)] (fun z=>‖z‖^2) := by
    apply IsBigO.of_bound ((a⁻¹)^2)
    refine Eventually.of_forall fun x=>?_
    by_cases hx : x=0
    · subst x
      simp [hZero]
    · let q := actualViterboUnitDirection x hx
      have h₁ : ‖x‖/r q≤‖x‖/a :=
        div_le_div_of_nonneg_left (norm_nonneg _) ha (haL q)
      have h₂ : (‖x‖/r q)^2≤(‖x‖/a)^2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hr q).le) h₁ _
      change ‖g x‖≤_
      change ‖actualViterboSphereGauge r x‖≤_
      rw [actualViterboSphereGauge,dif_pos hx,Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _)]
      calc
        (‖x‖/r q)^2 ≤ (‖x‖/a)^2 := h₂
        _ = (a⁻¹)^2*‖x‖^2 := by rw [div_eq_mul_inv,mul_pow,mul_comm]
  have ho : g =o[𝓝 (0:E)] (fun z : E=>z) :=
    hB.trans_isLittleO (isLittleO_norm_pow_id (by decide : 1<(2:ℕ)))
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  change (fun z : E=>g (0+z)-g 0-(0:E→L[ℝ]ℝ) z) =o[𝓝 (0:E)] (fun z=>z)
  simpa only [zero_add,hZero,zero_apply,sub_zero] using ho

variable [CompleteSpace E]

def actualViterboGaugeGradient (r : S→ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (actualViterboSphereGauge r) x)

theorem actual_viterbo_gauge_hasFDerivAt_gradient (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (x : E) :
    HasFDerivAt (actualViterboSphereGauge r) (innerSL ℝ (actualViterboGaugeGradient r x)) x := by
  have he := (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ (actualViterboSphereGauge r) x)
  change innerSL ℝ (actualViterboGaugeGradient r x)=fderiv ℝ (actualViterboSphereGauge r) x at he
  rw [he]
  by_cases hx : x=0
  · subst x
    exact (actual_viterbo_gauge_has_zero_derivative_at_origin r hr hR).differentiableAt.hasFDerivAt
  · exact ((actual_viterbo_gauge_contDiffOn_punctured r hr hR).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt

theorem actual_viterbo_gauge_gradient_zero (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) : actualViterboGaugeGradient r 0=0 := by
  rw [actualViterboGaugeGradient,(actual_viterbo_gauge_has_zero_derivative_at_origin r hr hR).fderiv,map_zero]

theorem actual_viterbo_gauge_gradient_smul (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (a : ℝ) (ha : 0<a) (x : E) :
    actualViterboGaugeGradient r (a•x)=a•actualViterboGaugeGradient r x := by
  let p := actualViterboGaugeGradient r
  let g := actualViterboSphereGauge r
  let A : E→L[ℝ]E := a•ContinuousLinearMap.id ℝ E
  have hm : (fun y : E=>g (A y))=(fun y=>a^2•g y) := by
    funext y
    by_cases hy : y=0
    · subst y
      simp [A,g,actualViterboSphereGauge]
    · exact actual_viterbo_gauge_homogeneity r y hy ha
  have h₁ : HasFDerivAt (fun y : E=>g (A y)) ((innerSL ℝ (p (a•x))).comp A) x :=
    (actual_viterbo_gauge_hasFDerivAt_gradient r hr hR (A x)).comp x A.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : E=>a^2•g y) (a^2•innerSL ℝ (p x)) x :=
    (actual_viterbo_gauge_hasFDerivAt_gradient r hr hR x).const_smul (a^2)
  rw [hm] at h₁
  have hc := h₁.unique h₂
  apply (InnerProductSpace.toDual ℝ E).injective
  change innerSL ℝ (p (a•x))=innerSL ℝ (a•p x)
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun L : E→L[ℝ]ℝ=>L v) hc
  change (innerSL ℝ (p (a•x))) (a•v) = a^2*(innerSL ℝ (p x)) v at hh
  rw [map_smul,smul_eq_mul,pow_two,mul_assoc] at hh
  have h := mul_left_cancel₀ ha.ne' hh
  change inner ℝ (p (a•x)) v=inner ℝ (a•p x) v
  rw [real_inner_smul_left]
  exact h

#print axioms actual_viterbo_gauge_has_zero_derivative_at_origin
#print axioms actual_viterbo_gauge_gradient_smul
end CannasHarness.Smooth.Ch11ViterboActualHomogeneousGaugeGradient

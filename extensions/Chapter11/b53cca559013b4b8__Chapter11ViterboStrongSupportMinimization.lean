import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-! A continuous Fréchet-differentiable function with a uniform positive
quadratic support bound has a unique global minimizer on a complete
normed space. The minimizing sequence is Cauchy by the midpoint gap;
weak compactness and minimizer witnesses are not assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch11ViterboStrongSupportMinimization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def ViterboStrongSupport (F : X→ℝ) (D : X→X→L[ℝ]ℝ) (c : ℝ) : Prop :=
  ∀ x u : X,F x+D x u+c*‖u‖^2≤F (x+u)

theorem viterbo_strong_support_midpoint (F : X→ℝ) (D : X→X→L[ℝ]ℝ) {c : ℝ}
    (hS : ViterboStrongSupport F D c) (x y : X) :
    2*F ((1/2:ℝ)•(x+y))+(c/2)*‖x-y‖^2≤F x+F y := by
  let z := (1/2:ℝ)•(x+y)
  let d := (1/2:ℝ)•(x-y)
  have hx : z+d=x := by dsimp [z,d]; module
  have hy : z+-d=y := by dsimp [z,d]; module
  have h1 := hS z d
  have h2 := hS z (-d)
  rw [hx] at h1
  rw [hy,map_neg,norm_neg] at h2
  have hn : ‖d‖^2=(1/4:ℝ)*‖x-y‖^2 := by
    dsimp [d]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    ring
  rw [hn] at h1 h2
  change 2*F z+(c/2)*‖x-y‖^2≤F x+F y
  linarith only [h1,h2]

theorem viterbo_strong_support_range_lower (F : X→ℝ) (D : X→X→L[ℝ]ℝ) {c : ℝ}
    (hc : 0<c) (hS : ViterboStrongSupport F D c) :
    BddBelow (range F) := by
  let C := ‖D 0‖
  refine ⟨F 0-C^2/(4*c),?_⟩
  rintro _ ⟨u,rfl⟩
  have hQ := hS 0 u
  rw [zero_add] at hQ
  have hD : -(C*‖u‖)≤D 0 u := by
    calc
      _≤-‖D 0 u‖ := neg_le_neg ((D 0).le_opNorm u)
      _≤_ := by rw [Real.norm_eq_abs]; exact neg_abs_le _
  have hsq : 0≤c*(‖u‖-C/(2*c))^2 := mul_nonneg hc.le (sq_nonneg _)
  have he : c*(‖u‖-C/(2*c))^2=c*‖u‖^2-C*‖u‖+C^2/(4*c) := by
    field_simp [hc.ne']
    ring
  rw [he] at hsq
  linarith only [hD,hQ,hsq]

theorem viterbo_strong_support_minimizer_unique (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    {c : ℝ} (hc : 0<c) (hS : ViterboStrongSupport F D c) {x y : X}
    (hx : ∀ w,F x≤F w) (hy : ∀ w,F y≤F w) : y=x := by
  by_contra hne
  have hP := viterbo_strong_support_midpoint F D hS y x
  have hL := hx ((1/2:ℝ)•(y+x))
  have hEq := le_antisymm (hy x) (hx y)
  have hp : 0<(c/2)*‖y-x‖^2 :=
    mul_pos (half_pos hc) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  linarith only [hP,hL,hEq,hp]

theorem viterbo_strong_support_minimum_derivative_zero (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) {x : X} (hx : ∀ w,F x≤F w) :
    D x=0 := by
  have hLocal : IsLocalMin F x := Filter.Eventually.of_forall hx
  exact hLocal.hasFDerivAt_eq_zero (hD x)

theorem viterbo_strong_support_zero_derivative_minimum (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    {c : ℝ} (hS : ViterboStrongSupport F D c) {x : X} (hx : D x=0) :
    ∀ y,F x+c*‖y-x‖^2≤F y := by
  intro y
  have h := hS x (y-x)
  have he : x+(y-x)=y := by abel
  rw [hx,zero_apply,add_zero,he] at h
  exact h

theorem viterbo_strong_support_minimum_exists_unique [CompleteSpace X]
    (F : X→ℝ) (D : X→X→L[ℝ]ℝ) {c : ℝ} (hc : 0<c) (hS : ViterboStrongSupport F D c)
    (hD : ∀x,HasFDerivAt F (D x) x) :
    ∃! z : X, (∀ w,F z≤F w) ∧ D z=0 := by
  let a := sInf (range F)
  let b : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have hA := viterbo_strong_support_range_lower F D hc hS
  have hal (w : X) : a≤F w := csInf_le hA ⟨w,rfl⟩
  have hb (n : ℕ) : 0<b n := by dsimp [b]; positivity
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ z : X, F z<a+b n := by
    obtain ⟨r,⟨z,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (range_nonempty F)
      (lt_add_of_pos_right a (hb n))
    exact ⟨z,hr⟩
  choose m hm using hex
  have hC : CauchySeq m := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hr : 0<c*η^2/4 := div_pos (mul_pos hc (pow_pos hη 2)) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 _ hr)
    refine ⟨N,fun n hn k hk=>?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hη.le).mp
    apply (mul_lt_mul_iff_right₀ (half_pos hc)).mp
    have hh := viterbo_strong_support_midpoint F D hS (m n) (m k)
    have hmin := hal ((1/2:ℝ)•(m n+m k))
    linarith only [hN n hn,hN k hk,hm n,hm k,hh,hmin]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hFlim : Tendsto (fun n=>F (m n)) atTop (𝓝 (F z)) :=
    (hD z).continuousAt.tendsto.comp hz
  have hUpper : Tendsto (fun n=>a+b n) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=a)).add ht
  have hmin : ∀ w,F z≤F w :=
    fun w=>(le_of_tendsto_of_tendsto' hFlim hUpper (fun n=>(hm n).le)).trans (hal w)
  refine ⟨z,⟨hmin,viterbo_strong_support_minimum_derivative_zero F D hD hmin⟩,?_⟩
  intro w hw
  exact viterbo_strong_support_minimizer_unique F D hc hS hmin hw.1

#print axioms viterbo_strong_support_midpoint
#print axioms viterbo_strong_support_minimum_exists_unique
end CannasHarness.Smooth.Ch11ViterboStrongSupportMinimization

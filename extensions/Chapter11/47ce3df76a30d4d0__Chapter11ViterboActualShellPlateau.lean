import CannasHarness.Chapter11ViterboActualExteriorRadialCap

/-! Splice a nonnegative collar-height function to the genuine
nonpositive-action exterior radial completion. A positive stationary
dual action can then only occur on a Hamiltonian level strictly
between the inside and outside plateau values. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualShellPlateau
open Ch11ViterboActualCriticalActionDensity Ch11ViterboActualExteriorRadialCap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboShellH (g : E→ℝ) (B a C : ℝ) (x : E) : ℝ :=
  C*g x+actualViterboExteriorRadialH B a 0 x

def actualViterboShellP (q : E→E) (B a C : ℝ) (x : E) : E :=
  C•q x+actualViterboExteriorRadialP B a x

theorem actual_viterbo_shell_H_smooth (g : E→ℝ) (hg : ContDiff ℝ ∞ g) (B a C : ℝ) :
    ContDiff ℝ ∞ (actualViterboShellH g B a C) :=
  (contDiff_const.mul hg).add (actual_viterbo_exterior_radial_H_smooth B a 0)

theorem actual_viterbo_shell_hasFDerivAt (g : E→ℝ) (q : E→E)
    (hq : ∀x,HasFDerivAt g (innerSL ℝ (q x)) x) (B a C : ℝ) (x : E) :
    HasFDerivAt (actualViterboShellH g B a C)
      (innerSL ℝ (actualViterboShellP q B a C x)) x := by
  have h := ((hq x).const_mul C).add (actual_viterbo_exterior_radial_H_actual_gradient B a 0 x)
  have he : C•innerSL ℝ (q x)+innerSL ℝ (actualViterboExteriorRadialP B a x)=
      innerSL ℝ (actualViterboShellP q B a C x) := by
    apply ContinuousLinearMap.ext
    intro v
    change C*inner ℝ (q x) v+inner ℝ (actualViterboExteriorRadialP B a x) v=
      inner ℝ (C•q x+actualViterboExteriorRadialP B a x) v
    rw [inner_add_left,real_inner_smul_left]
  exact he ▸ h

theorem actual_viterbo_gradient_zero_at_formal_global_min
    (H : E→ℝ) (p : E→E) (x : E) (hH : HasFDerivAt H (innerSL ℝ (p x)) x)
    (hx : ∀y,H x≤H y) : p x=0 := by
  have hM : IsLocalMin H x := Eventually.of_forall hx
  have he := congrArg (fun D : E→L[ℝ]ℝ=>D (p x)) (hM.hasFDerivAt_eq_zero hH)
  exact inner_self_eq_zero.mp he

theorem actual_viterbo_gradient_zero_at_formal_global_max
    (H : E→ℝ) (p : E→E) (x : E) (hH : HasFDerivAt H (innerSL ℝ (p x)) x)
    (hx : ∀y,H y≤H x) : p x=0 := by
  have hM : IsLocalMax H x := Eventually.of_forall hx
  have he := congrArg (fun D : E→L[ℝ]ℝ=>D (p x)) (hM.hasFDerivAt_eq_zero hH)
  exact inner_self_eq_zero.mp he

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_shell_nonnegative (g : E→ℝ) (hg : ∀x,0≤g x)
    (B a C : ℝ) (ha : 0<a) (hC : 0≤C) (x : E) :
    0≤actualViterboShellH g B a C x :=
  add_nonneg (mul_nonneg hC (hg x)) (actual_viterbo_exterior_H_at_least_plateau B a 0 ha x)

theorem actual_viterbo_shell_off_band_action_nonpositive
    (g : E→ℝ) (q : E→E) (hq : ∀x,HasFDerivAt g (innerSL ℝ (q x)) x)
    (hg : ∀x,g x∈Icc (0:ℝ) 1) (B a C : ℝ) (ha : 0<a) (hC : 0<C) (hC' : a*(B+1)≤C)
    (hOutside : ∀x,B<‖x‖^2→g x=1) (x : E)
    (hOut : actualViterboShellH g B a C x≤0 ∨ C≤actualViterboShellH g B a C x) :
    actualViterboCriticalActionDensity (actualViterboShellH g B a C) (actualViterboShellP q B a C) x≤0 := by
  let H := actualViterboShellH g B a C
  let p := actualViterboShellP q B a C
  have hNon : ∀y,0≤H y :=
    actual_viterbo_shell_nonnegative g (fun y=>(hg y).1) B a C ha hC.le
  rcases hOut with hx|hx
  · have hz : H x=0 := le_antisymm hx (hNon x)
    have hp0 : p x=0 := actual_viterbo_gradient_zero_at_formal_global_min H p x
      (actual_viterbo_shell_hasFDerivAt g q hq B a C x) (fun y=>by rw [hz]; exact hNon y)
    change actualViterboCriticalActionDensity H p x≤0
    rw [actualViterboCriticalActionDensity,hp0,hz,inner_zero_left,mul_zero,sub_zero]
  · change C≤H x at hx
    have hg1 : g x=1 := by
      by_cases hn : ‖x‖^2≤B
      · have hz := (actual_viterbo_exterior_radial_plateau B a 0 x hn).1
        change C≤C*g x+actualViterboExteriorRadialH B a 0 x at hx
        rw [hz,add_zero] at hx
        have hc : 1≤g x := (mul_le_mul_iff_right₀ hC).mp (by rwa [mul_one])
        exact le_antisymm (hg x).2 hc
      · exact hOutside x (lt_of_not_ge hn)
    have hqx : q x=0 :=
      actual_viterbo_gradient_zero_at_formal_global_max g q x (hq x) (fun y=>by rw [hg1]; exact (hg y).2)
    have hH : H x=actualViterboExteriorRadialH B a C x := by
      simp only [H,actualViterboShellH,hg1,mul_one,actualViterboExteriorRadialH,zero_add]
    have hP : p x=actualViterboExteriorRadialP B a x := by
      simp only [p,actualViterboShellP,hqx,smul_zero,zero_add]
    change (1/2:ℝ)*inner ℝ (p x) x-H x≤0
    rw [hH,hP]
    exact actual_viterbo_exterior_radial_action_nonpositive B a C ha hC' x

theorem actual_viterbo_shell_open_band_literal_collar
    (g : E→ℝ) (B a C : ℝ) (hC : 0<C) (ha : 0<a)
    (hOutside : ∀x,B<‖x‖^2→g x=1) {x : E}
    (hx : actualViterboShellH g B a C x∈Ioo (0:ℝ) C) :
    g x∈Ioo (0:ℝ) 1 ∧ ‖x‖^2≤B ∧ actualViterboShellH g B a C x=C*g x := by
  have hw : ‖x‖^2≤B := by
    by_contra hn
    have h1 := hOutside x (lt_of_not_ge hn)
    have hE := actual_viterbo_exterior_H_at_least_plateau B a 0 ha x
    have hh := hx.2
    change C*g x+actualViterboExteriorRadialH B a 0 x<C at hh
    rw [h1,mul_one] at hh
    linarith only [hE,hh]
  have he : actualViterboShellH g B a C x=C*g x := by
    rw [actualViterboShellH,(actual_viterbo_exterior_radial_plateau B a 0 x hw).1,add_zero]
  have hLo := hx.1
  have hHi := hx.2
  rw [he] at hLo hHi
  have hgLo : 0<g x := (mul_lt_mul_iff_right₀ hC).mp (by simpa only [mul_zero] using hLo)
  have hgHi : g x<1 := (mul_lt_mul_iff_right₀ hC).mp (by simpa only [mul_one] using hHi)
  exact ⟨⟨hgLo,hgHi⟩,hw,he⟩

#print axioms actual_viterbo_shell_off_band_action_nonpositive
#print axioms actual_viterbo_shell_open_band_literal_collar
end CannasHarness.Smooth.Ch11ViterboActualShellPlateau


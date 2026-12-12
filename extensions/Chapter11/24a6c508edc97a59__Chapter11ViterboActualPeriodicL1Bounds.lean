import CannasHarness.Chapter11ViterboActualSmoothPeriodicInverse

/-! Genuine L¹ control of the smooth Viterbo inverse on the
actual period interval. Constants are uniform in the forcing and
depend only on J and the actual nonresonant monodromy inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicL1Bounds
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_rotation_norm_bound (J : E→L[ℝ]E) (t : ℝ) (u : E) :
    ‖actualViterboRotation J t u‖≤(1+‖J‖)*‖u‖ := by
  have hc : ‖Real.cos t‖≤1 := by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hs : ‖Real.sin t‖≤1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  rw [actual_viterbo_rotation_eval]
  calc
    ‖Real.cos t•u+Real.sin t•J u‖ ≤ ‖Real.cos t•u‖+‖Real.sin t•J u‖ := norm_add_le _ _
    _ ≤ 1*‖u‖+1*‖J u‖ := by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _ ≤ 1*‖u‖+‖J‖*‖u‖ := by simp only [one_mul]; exact add_le_add_right (J.le_opNorm u) _
    _ = _ := by ring

def actualViterboL1BoundConst (J : E→L[ℝ]E) (k T : ℝ) : ℝ :=
  (1+‖J‖)*(‖actualViterboMonodromyInverse J (k*T)‖+1)*((1+‖J‖)*‖J‖)

theorem actual_viterbo_L1_const_nonneg (J : E→L[ℝ]E) (k T : ℝ) :
    0≤actualViterboL1BoundConst J k T := by unfold actualViterboL1BoundConst; positivity

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem actual_viterbo_primitive_L1_bound (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) {T t : ℝ} (ht₀ : 0≤t) (ht : t≤T) :
    ‖actualViterboPrimitive J k f t‖≤((1+‖J‖)*‖J‖)*(∫ u in (0:ℝ)..T,‖f u‖) := by
  let g := actualViterboIntegrand J k f
  let A : ℝ := (1+‖J‖)*‖J‖
  have ha : 0≤A := by dsimp [A]; positivity
  have hgn : Continuous (fun s=>‖g s‖) := (actual_viterbo_integrand_smooth J k f hf).continuous.norm
  have hfn : Continuous (fun s=>‖f s‖) := hf.continuous.norm
  have hi (s : ℝ) : ‖g s‖≤A*‖f s‖ := by
    calc
      ‖g s‖≤(1+‖J‖)*‖J (f s)‖ := actual_viterbo_rotation_norm_bound J _ _
      _≤(1+‖J‖)*(‖J‖*‖f s‖) :=
        mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)
      _=A*‖f s‖ := by unfold A; ring
  have hmono : (∫ u in (0:ℝ)..t,‖f u‖)≤∫ u in (0:ℝ)..T,‖f u‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht₀ ht
      (Eventually.of_forall fun u=>norm_nonneg (f u)) (hfn.intervalIntegrable 0 T)
  calc
    ‖actualViterboPrimitive J k f t‖≤∫ u in (0:ℝ)..t,‖g u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht₀
    _≤∫ u in (0:ℝ)..t,A*‖f u‖ :=
      intervalIntegral.integral_mono_on ht₀ (hgn.intervalIntegrable 0 t)
        ((continuous_const.mul hfn).intervalIntegrable 0 t) (fun u _=>hi u)
    _=A*(∫ u in (0:ℝ)..t,‖f u‖) := intervalIntegral.integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left hmono ha

omit [CompleteSpace E] in
theorem actual_viterbo_inverse_actual_L1_bound (J : E→L[ℝ]E) (k T : ℝ)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht₀ : 0≤t) (ht : t≤T) :
    ‖actualViterboPeriodicInverse J k T f t‖≤
      actualViterboL1BoundConst J k T*(∫ s in (0:ℝ)..T,‖f s‖) := by
  let g := actualViterboPrimitive J k f
  let L := actualViterboMonodromyInverse J (k*T)
  let C : ℝ := 1+‖J‖
  let A : ℝ := C*‖J‖
  let B : ℝ := ∫ s in (0:ℝ)..T,‖f s‖
  have ht' : 0≤T := ht₀.trans ht
  have haT : ‖g T‖≤A*B := actual_viterbo_primitive_L1_bound J k f hf ht' le_rfl
  have ha : ‖g t‖≤A*B := actual_viterbo_primitive_L1_bound J k f hf ht₀ ht
  have hC : 0≤C := by dsimp [C]; positivity
  rw [actualViterboPeriodicInverse]
  change ‖actualViterboRotation J ((-k)*t) (L (g T)+g t)‖≤_
  calc
    ‖actualViterboRotation J ((-k)*t) (L (g T)+g t)‖≤C*‖L (g T)+g t‖ :=
      actual_viterbo_rotation_norm_bound J _ _
    _≤C*(‖L‖*(A*B)+A*B) := by
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ha)) hC
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left haT (norm_nonneg _))
    _=actualViterboL1BoundConst J k T*B := by unfold actualViterboL1BoundConst A C L; ring

theorem actual_viterbo_inverse_derivative_L1_bound (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (f : ℝ→E) (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (ht₀ : 0≤t) (ht : t≤T) :
    ‖deriv (actualViterboPeriodicInverse J k T f) t‖≤‖J‖*‖f t‖+
      |k| *‖J‖*actualViterboL1BoundConst J k T*(∫ s in (0:ℝ)..T,‖f s‖) := by
  let x := actualViterboPeriodicInverse J k T f
  have hex : ‖x t‖≤actualViterboL1BoundConst J k T*(∫ s in (0:ℝ)..T,‖f s‖) :=
    actual_viterbo_inverse_actual_L1_bound J k T f hf ht₀ ht
  have hd := (actual_viterbo_periodic_inverse_derivative J hJ k T f hf t).deriv
  change deriv x t=J (f t)-k•J (x t) at hd
  change ‖deriv x t‖≤_
  rw [hd]
  calc
    ‖J (f t)-k•J (x t)‖≤‖J (f t)‖+‖k•J (x t)‖ := norm_sub_le _ _
    _≤‖J‖*‖f t‖+|k| *(‖J‖*‖x t‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (J.le_opNorm _) (mul_le_mul_of_nonneg_left (J.le_opNorm _) (abs_nonneg _))
    _≤‖J‖*‖f t‖+|k| *(‖J‖*(actualViterboL1BoundConst J k T*(∫ s in (0:ℝ)..T,‖f s‖))) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hex (norm_nonneg _)) (abs_nonneg _)) _
    _=_ := by ring

#print axioms actual_viterbo_primitive_L1_bound
#print axioms actual_viterbo_inverse_actual_L1_bound
#print axioms actual_viterbo_inverse_derivative_L1_bound
end CannasHarness.Smooth.Ch11ViterboActualPeriodicL1Bounds


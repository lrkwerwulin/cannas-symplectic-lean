import CannasHarness.CodexAIGCChapter24WeightedCircleOrbitTopology

/-! Cannas §24.5: the underlying topological space of the teardrop.
This is not an assertion about the smooth orbifold atlas or cone angles. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

abbrev TeardropSphereAmbient := WithLp 2 (ℝ × ℂ)
abbrev TeardropUnitSphere2 := Metric.sphere (0 : TeardropSphereAmbient) 1

theorem teardropSphereAmbient_finrank : Module.finrank ℝ TeardropSphereAmbient = 3 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).toLinearEquiv.finrank_eq]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

private def strip := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ

private def tcoord (x : TeardropUnitSphere2) : ℝ :=
  ((strip x.val).1 + 1) / 2

private theorem sphere_coords (x : TeardropUnitSphere2) :
    (strip x.val).1 ^ 2 + Complex.normSq (strip x.val).2 = 1 := by
  have hx := x.property
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have h := WithLp.prod_norm_sq_eq_of_L2 x.val
  rw [hx, one_pow, ← Complex.normSq_eq_norm_sq, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

private theorem t_bounds (x : TeardropUnitSphere2) : 0 ≤ tcoord x ∧ tcoord x ≤ 1 := by
  have hx : (strip x.val).1 ^ 2 ≤ 1 := by
    linarith [sphere_coords x, Complex.normSq_nonneg (strip x.val).2]
  unfold tcoord
  constructor
  · by_contra! hn
    nlinarith [sq_nonneg ((strip x.val).1 + 1)]
  · by_contra! hn
    nlinarith [sq_nonneg ((strip x.val).1 - 1)]

private theorem sphere_phase (x : TeardropUnitSphere2) :
    Complex.normSq (strip x.val).2 = 4 * tcoord x * (1 - tcoord x) := by
  unfold tcoord
  nlinarith [sphere_coords x]

private def radialSquared (k : ℕ) (C t : ℝ) : ℝ := C ^ (k + 1) / (4 * k) * t ^ (k - 1)
private def radial (k : ℕ) (C t : ℝ) : ℝ := Real.sqrt (radialSquared k C t)

private theorem radial_nonneg (k : ℕ) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    0 ≤ radialSquared k C t := by
  unfold radialSquared
  positivity

private theorem radial_pos (k : ℕ) (hk : 2 ≤ k) {C t : ℝ}
    (hC : 0 < C) (ht : 0 < t) : 0 < radial k C t := by
  apply Real.sqrt_pos.2
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold radialSquared
  positivity

private theorem radial_formula (k : ℕ) (hk : 2 ≤ k) {C t : ℝ}
    (_hC : 0 ≤ C) (_ht : 0 ≤ t) :
    radialSquared k C t * (4 * t * (1 - t)) =
      ((C - C * t) / k) * (C * t) ^ k := by
  have he : k - 1 + 1 = k := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold radialSquared
  calc
    _ = (C^k * C / k) * (t^(k-1)*t) * (1-t) := by
      rw [pow_succ C]
      field_simp
    _ = _ := by
      rw [← pow_succ t, he, mul_pow]
      field_simp

private def toLocus (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (x : TeardropUnitSphere2) : weightedInvariantRange k ξ := by
  let C := -2 * ξ
  have hC : 0 < C := by dsimp [C]; linarith
  let t := tcoord x
  have ht := t_bounds x
  refine ⟨(C*t,(radial k C t : ℂ) * (strip x.val).2), ?_⟩
  apply (mem_weightedInvariantRange_iff k hk ξ _).mpr
  change 0 ≤ C*t ∧ C*t ≤ C ∧ _
  refine ⟨mul_nonneg hC.le ht.1, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left ht.2 hC.le
  · change Complex.normSq ((radial k C t : ℂ) * (strip x.val).2) =
      ((C - C*t) / k) * (C*t)^k
    rw [map_mul, Complex.normSq_ofReal, ← pow_two]
    rw [show (radial k C t) ^ 2 = radialSquared k C t from
      Real.sq_sqrt (radial_nonneg k hC.le ht.1), sphere_phase]
    exact radial_formula k hk hC.le ht.1

private theorem continuous_toLocus (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    Continuous (toLocus k hk ξ hξ) := by
  have h1 : Continuous (fun x : TeardropUnitSphere2 => (strip x.val).1) :=
    continuous_fst.comp (strip.continuous.comp continuous_subtype_val)
  have h2 : Continuous (fun x : TeardropUnitSphere2 => (strip x.val).2) :=
    continuous_snd.comp (strip.continuous.comp continuous_subtype_val)
  have ht : Continuous tcoord := (h1.add continuous_const).div_const 2
  have hr : Continuous (fun x : TeardropUnitSphere2 => radial k (-2 * ξ) (tcoord x)) := by
    unfold radial radialSquared
    exact Real.continuous_sqrt.comp (continuous_const.mul (ht.pow (k-1)))
  exact ((continuous_const.mul ht).prodMk
    ((Complex.continuous_ofReal.comp hr).mul h2)).subtype_mk _

private theorem toLocus_injective (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    Function.Injective (toLocus k hk ξ hξ) := by
  intro x y he
  let C := -2 * ξ
  have hC : 0 < C := by dsimp [C]; linarith
  have h1 : C*tcoord x = C*tcoord y := congrArg (fun z => z.val.1) he
  have ht := mul_left_cancel₀ hC.ne' h1
  have h2 : (radial k C (tcoord x) : ℂ) * (strip x.val).2 =
      (radial k C (tcoord y) : ℂ) * (strip y.val).2 := congrArg (fun z => z.val.2) he
  apply Subtype.ext
  apply strip.injective
  apply Prod.ext
  · unfold tcoord at ht
    linarith
  · by_cases hzero : tcoord x = 0
    · have hx : (strip x.val).2 = 0 :=
        Complex.normSq_eq_zero.mp (by simpa [hzero] using sphere_phase x)
      have hy : (strip y.val).2 = 0 :=
        Complex.normSq_eq_zero.mp (by simpa [← ht,hzero] using sphere_phase y)
      exact hx.trans hy.symm
    · have hp : 0 < radial k C (tcoord x) :=
        radial_pos k hk hC (lt_of_le_of_ne (t_bounds x).1 (Ne.symm hzero))
      rw [← ht] at h2
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne') h2

private theorem nativeSphere_of_coords (a : ℝ) (b : ℂ)
    (h : a ^ 2 + Complex.normSq b = 1) :
    strip.symm (a,b) ∈ (TeardropUnitSphere2 : Set TeardropSphereAmbient) := by
  rw [Metric.mem_sphere, dist_zero_right]
  have he := WithLp.prod_norm_sq_eq_of_L2 (strip.symm (a,b))
  rw [← Complex.normSq_eq_norm_sq, Real.norm_eq_abs, sq_abs] at he
  change ‖strip.symm (a,b)‖ ^ 2 = _ at he
  change ‖strip.symm (a,b)‖ ^ 2 =
    (strip (strip.symm (a,b))).1^2 + Complex.normSq (strip (strip.symm (a,b))).2 at he
  rw [strip.apply_symm_apply] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [he,h,one_pow]

private theorem toLocus_surjective (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    Function.Surjective (toLocus k hk ξ hξ) := by
  intro y
  let C := -2 * ξ
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨h0,h1,hy⟩ := (mem_weightedInvariantRange_iff k hk ξ y.val).mp y.property
  let t := y.val.1 / C
  have ht : 0 ≤ t := div_nonneg h0 hC.le
  have hCt : C*t = y.val.1 := by dsimp [t]; rw [mul_comm,div_mul_cancel₀ _ hC.ne']
  have hy' : Complex.normSq y.val.2 = radialSquared k C t * (4*t*(1-t)) := by
    rw [radial_formula k hk hC.le ht, hCt]
    exact hy
  by_cases hz : t = 0
  · let x : TeardropUnitSphere2 :=
      ⟨strip.symm (-1,0),nativeSphere_of_coords (-1) 0 (by norm_num)⟩
    have hxt : tcoord x = t := by
      unfold tcoord
      change ((strip (strip.symm (-1,0))).1 + 1) / 2 = t
      rw [strip.apply_symm_apply,hz]
      norm_num
    have hphase : y.val.2 = 0 := Complex.normSq_eq_zero.mp (by simpa [hz] using hy')
    refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change C*tcoord x = y.val.1
      rw [hxt,hCt]
    · change (radial k C (tcoord x) : ℂ) * (strip (strip.symm (-1,0))).2 = y.val.2
      simp [hphase]
  · have hpos : 0 < radial k C t := radial_pos k hk hC (lt_of_le_of_ne ht (Ne.symm hz))
    have hne : (radial k C t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    let b : ℂ := y.val.2 / (radial k C t : ℂ)
    have hb : Complex.normSq b = 4*t*(1-t) := by
      unfold b
      rw [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
      rw [show (radial k C t)^2 = radialSquared k C t from
        Real.sq_sqrt (radial_nonneg k hC.le ht), hy']
      apply mul_div_cancel_left₀
      exact (Real.sqrt_pos.mp hpos).ne'
    let x : TeardropUnitSphere2 := ⟨strip.symm (2*t-1,b),
      nativeSphere_of_coords (2*t-1) b (by rw [hb]; ring)⟩
    have hxt : tcoord x = t := by
      unfold tcoord
      change ((strip (strip.symm (2*t-1,b))).1 + 1) / 2 = t
      rw [strip.apply_symm_apply]
      change (2*t-1+1)/2 = t
      ring
    refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change C*tcoord x = y.val.1
      rw [hxt,hCt]
    · change (radial k C (tcoord x) : ℂ) * (strip (strip.symm (2*t-1,b))).2 = y.val.2
      rw [strip.apply_symm_apply,hxt]
      change (radial k C t : ℂ) * (y.val.2 / (radial k C t : ℂ)) = y.val.2
      rw [mul_comm, div_mul_cancel₀ _ hne]

/-- The actual invariant range is homeomorphic to the unit sphere in the
real Euclidean three-space ℝ × ℂ. -/
def invariantRangeHomeomorphSphere2 (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    weightedInvariantRange k ξ ≃ₜ TeardropUnitSphere2 := by
  letI : CompactSpace TeardropUnitSphere2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : TeardropSphereAmbient) 1)
  let e := Equiv.ofBijective _ ⟨toLocus_injective k hk ξ hξ,toLocus_surjective k hk ξ hξ⟩
  exact ((show Continuous e from continuous_toLocus k hk ξ hξ).homeoOfEquivCompactToT2).symm

/-- The underlying topological quotient of the actual weighted action. -/
def negativeLevelOrbitHomeomorphSphere2 (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    MulAction.orbitRel.Quotient Circle (NegativeLevel k ξ) ≃ₜ TeardropUnitSphere2 :=
  (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).trans
    (invariantRangeHomeomorphSphere2 k hk ξ hξ)

#print axioms teardropSphereAmbient_finrank
#print axioms invariantRangeHomeomorphSphere2
#print axioms negativeLevelOrbitHomeomorphSphere2
end CannasHarness.Smooth.Ch24WeightedCircle

import CannasHarness.Chapter05SupportedAxisCutIsotopy
import CannasHarness.Chapter05NativePlaneDisplacementAngle

/-! Two distinct radial endpoints at an equal positive real-plane
radius have an explicit linear coordinate taking their two vectors
to opposite open half-planes. First normalize in the Euclidean norm
for the separating direction, while retaining literally the original
product-plane norm hypothesis on the two endpoints. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeRadialSeparatingCoordinate
open Set Function Topology
open Ch05LiteralStripPlaneExtension Ch05NativePlaneDisplacementAngle

private def euclidianLength (u : Plane) : ℝ := ‖planeComplex u‖

private abbrev normRadial (u : Plane) : Plane := (euclidianLength u)⁻¹ • u

private theorem length_pos {u : Plane} (h : u ≠ 0) : 0 < euclidianLength u :=
  norm_pos_iff.mpr (fun he => h (planeComplex.injective (he.trans (map_zero planeComplex).symm)))

private theorem smul_normRadial {u : Plane} (h : u ≠ 0) : euclidianLength u • normRadial u = u := by
  rw [smul_smul, mul_inv_cancel₀ (length_pos h).ne', one_smul]

private theorem normRadial_euclidian_length {u : Plane} (h : u ≠ 0) :
    euclidianLength (normRadial u) = 1 := by
  change ‖planeComplex ((euclidianLength u)⁻¹ • u)‖ = 1
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (length_pos h))]
  exact inv_mul_cancel₀ (length_pos h).ne'

private theorem normRadial_sq_sum {u : Plane} (h : u ≠ 0) :
    (normRadial u).1 ^ 2 + (normRadial u).2 ^ 2 = 1 := by
  let V := normRadial u
  have hv : ‖planeComplex V‖ = 1 := normRadial_euclidian_length h
  have hh := Complex.normSq_eq_norm_sq (planeComplex V)
  rw [Complex.normSq_apply, hv] at hh
  change V.1 * V.1 + V.2 * V.2 = (1 : ℝ) ^ 2 at hh
  simpa only [pow_two, one_mul] using hh

private theorem normRadial_distinct {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (he : ‖u‖ = ‖v‖) : normRadial u ≠ normRadial v := by
  intro h
  have huE := smul_normRadial hu
  have hvE := smul_normRadial hv
  have hV : ‖normRadial v‖ ≠ 0 := by
    intro h0
    have hz := norm_eq_zero.mp h0
    exact hv (by rw [← hvE, hz, smul_zero])
  have hnorm (a : ℝ) (ha : 0 < a) (w : Plane) : ‖a • w‖ = a * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hN : euclidianLength u * ‖normRadial v‖ = euclidianLength v * ‖normRadial v‖ := by
    calc
      _ = ‖euclidianLength u • normRadial v‖ := (hnorm _ (length_pos hu) _).symm
      _ = ‖u‖ := by rw [← h, huE]
      _ = ‖v‖ := he
      _ = ‖euclidianLength v • normRadial v‖ := congrArg norm hvE.symm
      _ = _ := hnorm _ (length_pos hv) _
  have hc := mul_right_cancel₀ hV hN
  exact hne (huE.symm.trans (by rw [h,hc,hvE]))

private def rotateScale (c : ℂ) (hc : c ≠ 0) : Plane ≃L[ℝ] Plane :=
  (planeComplex.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 c hc))).trans
    planeComplex.symm

private theorem rotateScale_real (x y : ℝ) (h : Complex.mk x (-y) ≠ 0) (p : Plane) :
    (rotateScale (Complex.mk x (-y)) h p).1 = x * p.1 + y * p.2 := by
  change (Complex.mk x (-y) * planeComplex p).re = x * p.1 + y * p.2
  rw [Complex.mul_re]
  change x * p.1 - -y * p.2 = x * p.1 + y * p.2
  ring

theorem distinct_equal_radius_vectors_have_linear_separation {u v : Plane}
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) (he : ‖u‖ = ‖v‖) :
    ∃ T : Plane ≃L[ℝ] Plane, (T u).1 < 0 ∧ 0 < (T v).1 := by
  let U := normRadial u
  let V := normRadial v
  have huv : U ≠ V := normRadial_distinct hu hv hne he
  let x := V.1 - U.1
  let y := V.2 - U.2
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  have hc : Complex.mk x (-y) ≠ 0 := by
    intro h
    have hf := congrArg Complex.re h
    have hs := congrArg Complex.im h
    change x = 0 at hf
    change -y = 0 at hs
    exact hxy.elim (fun h => h hf) (fun h => h (neg_eq_zero.mp hs))
  let T := rotateScale (Complex.mk x (-y)) hc
  have hU : U.1 ^ 2 + U.2 ^ 2 = 1 := normRadial_sq_sum hu
  have hV : V.1 ^ 2 + V.2 ^ 2 = 1 := normRadial_sq_sum hv
  have hp : 0 < (V.1 - U.1)^2 + (V.2 - U.2)^2 := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hdU : (T U).1 < 0 := by
    rw [show T = rotateScale (Complex.mk x (-y)) hc from rfl, rotateScale_real]
    change (V.1 - U.1) * U.1 + (V.2 - U.2) * U.2 < 0
    nlinarith
  have hdV : 0 < (T V).1 := by
    rw [show T = rotateScale (Complex.mk x (-y)) hc from rfl, rotateScale_real]
    change 0 < (V.1 - U.1) * V.1 + (V.2 - U.2) * V.2
    nlinarith
  refine ⟨T,?_ ,?_⟩
  · have h : (T u).1 = euclidianLength u * (T U).1 := by
      have hh := congrArg (fun p => (T p).1) (smul_normRadial hu)
      rw [map_smul] at hh
      exact hh.symm
    rw [h]
    exact mul_neg_of_pos_of_neg (length_pos hu) hdU
  · have h : (T v).1 = euclidianLength v * (T V).1 := by
      have hh := congrArg (fun p => (T p).1) (smul_normRadial hv)
      rw [map_smul] at hh
      exact hh.symm
    rw [h]
    exact mul_pos (length_pos hv) hdV

#print axioms distinct_equal_radius_vectors_have_linear_separation
end CannasHarness.Ch05NativeRadialSeparatingCoordinate

import CannasHarness.Chapter30ActualCanonicalPfaffianEvaluation

/-! Real symplectic Gram step for two distinct complex lines. The
second vector is corrected inside the first complex line only. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem native_hofer_actual_alternating_pair_skew
    (B : LinearMap.BilinForm ℝ V) (hAlt : ∀ v,B v v=0) (x y : V) :
    B y x= -B x y := by
  have h := hAlt (x+y)
  simp only [B.add_left,B.add_right,hAlt,zero_add,add_zero] at h
  linarith only [h]

theorem native_hofer_actual_complex_pair_mixed_neg
    (B : LinearMap.BilinForm ℝ V) (J : V→ₗ[ℝ]V)
    (hSquare : ∀ v,J (J v) = -v) (hInv : ∀ v w,B (J v) (J w)=B v w)
    (x y : V) : B (J x) y= -B x (J y) := by
  have h := hInv x (J y)
  rw [hSquare,B.neg_right] at h
  linarith only [h]

theorem native_hofer_actual_transverse_complex_lines_positive_orthogonal_pair
    (B : LinearMap.BilinForm ℝ V) (J : V→ₗ[ℝ]V)
    (hAlt : ∀ v,B v v=0) (hSquare : ∀ v,J (J v)= -v)
    (hInv : ∀ v w,B (J v) (J w)=B v w)
    (hPositive : ∀ v,v≠0→0<B v (J v))
    (x y : V) (hx : x≠0) (hTrans : ∀ c d : ℝ,y≠c • x+d • J x) :
    ∃ (c d : ℝ) (z : V),
      y=c • x+d • J x+z ∧
      J y=c • J x-d • x+J z ∧
      B x z=0 ∧ B x (J z)=0 ∧ B (J x) z=0 ∧ B (J x) (J z)=0 ∧
      0<B x (J x) ∧ 0<B z (J z) := by
  let p := B x (J x)
  have hp : 0<p := hPositive x hx
  let c := B x (J y)/p
  let d := B x y/p
  let z := y-c • x-d • J x
  have hc : c*p=B x (J y) := div_mul_cancel₀ _ hp.ne'
  have hd : d*p=B x y := div_mul_cancel₀ _ hp.ne'
  have hy : y=c • x+d • J x+z := by dsimp only [z]; abel
  have hJy : J y=c • J x-d • x+J z := by
    have h := congrArg J hy
    simpa only [map_add,map_smul,hSquare,smul_neg,sub_eq_add_neg] using h
  have hXz : B x z=0 := by
    change B x (y-c • x-d • J x)=0
    simp only [B.sub_right,B.smul_right,hAlt,mul_zero,sub_zero]
    exact sub_eq_zero.mpr hd.symm
  have hJz : J z=J y-c • J x+d • x := by
    change J (y-c • x-d • J x)=_
    simp only [map_sub,map_smul,hSquare,smul_neg,sub_neg_eq_add]
  have hXJz : B x (J z)=0 := by
    rw [hJz]
    simp only [B.add_right,B.sub_right,B.smul_right,hAlt,mul_zero,add_zero]
    exact sub_eq_zero.mpr hc.symm
  have hJXz : B (J x) z=0 := by
    rw [native_hofer_actual_complex_pair_mixed_neg B J hSquare hInv,hXJz,neg_zero]
  have hJXJz : B (J x) (J z)=0 := (hInv x z).trans hXz
  have hz : z≠0 := by
    intro hz
    apply hTrans c d
    exact hy.trans (by rw [hz,add_zero])
  exact ⟨c,d,z,hy,hJy,hXz,hXJz,hJXz,hJXJz,hp,hPositive z hz⟩

#print axioms native_hofer_actual_alternating_pair_skew
#print axioms native_hofer_actual_complex_pair_mixed_neg
#print axioms native_hofer_actual_transverse_complex_lines_positive_orthogonal_pair
end CannasHarness.Smooth.Ch11HoferNativeIntersection

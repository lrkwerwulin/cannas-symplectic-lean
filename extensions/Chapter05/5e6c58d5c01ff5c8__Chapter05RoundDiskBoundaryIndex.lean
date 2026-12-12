import CannasHarness.Chapter05NativePlaneDisplacementAngle

/-! The actual displacement winding is +1 on the ordinary positively
oriented round disk boundary whenever the boundary is sent into the
disk and has no fixed point. Contract the image toward the center,
not the boundary parameter. This is the final round-disk index
calculation, not a Jordan-to-round straightening claim. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05RoundDiskBoundaryIndex
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle

def roundBoundary (m : VectorPlane) (r : ℝ) : C(I, VectorPlane) where
  toFun t := m + r • planeComplex.symm (turnCircleHomeomorph (standardTurn t) : ℂ)
  continuous_toFun := continuous_const.add (continuous_const.smul
    (planeComplex.symm.continuous.comp (continuous_subtype_val.comp
      (turnCircleHomeomorph.continuous.comp standardTurn.continuous))))

theorem roundBoundary_closed (m : VectorPlane) (r : ℝ) : roundBoundary m r 0 = roundBoundary m r 1 := by
  change m + r • planeComplex.symm (turnCircleHomeomorph (standardTurn 0) : ℂ) =
    m + r • planeComplex.symm (turnCircleHomeomorph (standardTurn 1) : ℂ)
  rw [standardTurn_closed]

private theorem roundBoundary_vector_complex (m : VectorPlane) (r : ℝ) (t : I) :
    planeComplex (roundBoundary m r t - m) = (r : ℂ) * (turnCircleHomeomorph (standardTurn t) : ℂ) := by
  change planeComplex (m + r • planeComplex.symm (turnCircleHomeomorph (standardTurn t) : ℂ) - m) = _
  rw [add_sub_cancel_left, map_smul, planeComplex.apply_symm_apply, Complex.real_smul]

theorem roundBoundary_radius (m : VectorPlane) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    ‖planeComplex (roundBoundary m r t - m)‖ = r := by
  rw [roundBoundary_vector_complex, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

private theorem roundBoundary_vec_ne_zero (m : VectorPlane) {r : ℝ} (hr : 0 < r) (t : I) :
    roundBoundary m r t - m ≠ 0 := by
  intro h
  have hn := roundBoundary_radius m hr.le t
  rw [h, map_zero, norm_zero] at hn
  exact hr.ne' hn.symm

private theorem roundBoundary_direction (m : VectorPlane) {r : ℝ} (hr : 0 < r) (t : I) :
    planeAngle ⟨roundBoundary m r t - m, roundBoundary_vec_ne_zero m hr t⟩ = standardTurn t := by
  apply turnCircleHomeomorph.injective
  change turnCircleHomeomorph (turnCircleHomeomorph.symm (unitDirection _)) =
    turnCircleHomeomorph (standardTurn t)
  rw [turnCircleHomeomorph.apply_symm_apply]
  apply Circle.ext
  change planeComplex (roundBoundary m r t - m) /
    ((‖planeComplex (roundBoundary m r t - m)‖ : ℝ) : ℂ) = _
  rw [roundBoundary_radius m hr.le t, roundBoundary_vector_complex]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')

def roundBoundaryDisplacementAngle (f : VectorPlane → VectorPlane) (hf : Continuous f)
    (m : VectorPlane) (r : ℝ) (hfix : ∀ t, f (roundBoundary m r t) ≠ roundBoundary m r t) :
    C(I, TurnCircle) where
  toFun t := planeAngle (vectorBetween (roundBoundary m r t) (f (roundBoundary m r t)) (hfix t))
  continuous_toFun := planeAngle.continuous.comp
    (((hf.comp (roundBoundary m r).continuous).sub (roundBoundary m r).continuous).subtype_mk
      (fun t => sub_ne_zero.mpr (hfix t)))

/-- Literal positive index one for the round-boundary displacement
loop. This uses no topological degree supplier or separation theorem. -/
theorem round_boundary_displacement_winding_one (f : VectorPlane → VectorPlane) (hf : Continuous f)
    (m : VectorPlane) {r : ℝ} (hr : 0 < r)
    (hball : ∀ t, ‖planeComplex (f (roundBoundary m r t) - m)‖ ≤ r)
    (hfix : ∀ t, f (roundBoundary m r t) ≠ roundBoundary m r t) :
    ∃ h : roundBoundaryDisplacementAngle f hf m r hfix 0 =
        roundBoundaryDisplacementAngle f hf m r hfix 1,
      nativeWinding (roundBoundaryDisplacementAngle f hf m r hfix) h = 1 := by
  let γ := roundBoundary m r
  let W : I × I → VectorPlane := fun v => (1 - (v.1 : ℝ)) • (f (γ v.2) - m) - (γ v.2 - m)
  have hW : Continuous W := by
    have hγ : Continuous (fun v : I × I => γ v.2) := γ.continuous.comp continuous_snd
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hf.comp hγ).sub continuous_const)).sub (hγ.sub continuous_const)
  have hNZ (v : I × I) : W v ≠ 0 := by
    intro h
    change (1 - (v.1 : ℝ)) • (f (γ v.2) - m) - (γ v.2 - m) = 0 at h
    have he := sub_eq_zero.mp h
    by_cases h0 : v.1 = 0
    · have h0r : (v.1 : ℝ) = 0 := by rw [h0]; rfl
      have hh : f (γ v.2) - m = γ v.2 - m := by simpa only [h0r, sub_zero, one_smul] using he
      exact hfix v.2 (by simpa only [sub_add_cancel] using congrArg (fun x : VectorPlane => x + m) hh)
    · have ht' : (v.1 : ℝ) ≠ 0 := fun he0 => h0 (Subtype.ext he0)
      have ht : 0 < (v.1 : ℝ) := lt_of_le_of_ne v.1.2.1 ht'.symm
      have hm : 0 ≤ 1 - (v.1 : ℝ) := sub_nonneg.mpr v.1.2.2
      have hN := congrArg (fun z : VectorPlane => ‖planeComplex z‖) he
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, roundBoundary_radius m hr.le] at hN
      have hle := mul_le_mul_of_nonneg_left (hball v.2) hm
      have hl : (1 - (v.1 : ℝ)) * r < r := by nlinarith
      have hle' : r ≤ (1 - (v.1 : ℝ)) * r := hN.symm.trans_le hle
      exact (not_lt_of_ge hle') hl
  let C : C(I × I, TurnCircle) :=
    ⟨fun v => planeAngle ⟨W v, hNZ v⟩, planeAngle.continuous.comp (hW.subtype_mk hNZ)⟩
  have hC (t : I) : C (t, 0) = C (t, 1) := by
    apply congrArg planeAngle
    apply Subtype.ext
    change (1 - (t : ℝ)) • (f (γ 0) - m) - (γ 0 - m) =
      (1 - (t : ℝ)) • (f (γ 1) - m) - (γ 1 - m)
    rw [roundBoundary_closed m r]
  let D := roundBoundaryDisplacementAngle f hf m r hfix
  have hD0 : angularSlice C 0 = D := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • (f (γ t) - m) - (γ t - m) = f (γ t) - γ t
    have hz : ((0 : I) : ℝ) = 0 := rfl
    rw [hz, sub_zero, one_smul]
    abel
  let E : C(I, TurnCircle) :=
    ⟨fun t => standardTurn t + halfTurn, standardTurn.continuous.add continuous_const⟩
  have hE1 : angularSlice C 1 = E := by
    ext t
    change planeAngle ⟨W (1, t), hNZ (1, t)⟩ = standardTurn t + halfTurn
    rw [← roundBoundary_direction m hr t, ← planeAngle_neg]
    apply congrArg planeAngle
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • (f (γ t) - m) - (γ t - m) = -(γ t - m)
    have ho : ((1 : I) : ℝ) = 1 := rfl
    rw [ho, sub_self, zero_smul, zero_sub]
  have he : ∀ t : I, ((t : ℝ) : TurnCircle) = E t - E 0 := by
    intro t
    change ((t : ℝ) : TurnCircle) = ((t : ℝ) : TurnCircle) + halfTurn -
      (((0 : ℝ) : TurnCircle) + halfTurn)
    simp
  have hV : angularVariation E = 1 :=
    (congrArg (fun L : C(I, ℝ) => L 1)
      (relativePathAngle_unique E ⟨Subtype.val, continuous_subtype_val⟩ rfl he)).symm
  have hVar := angularVariation_family_constant_difference C
      (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rw [hD0, hE1, hV] at hVar
  have hD : D 0 = D 1 := by rw [← hD0]; exact hC 0
  have hz : (nativeWinding D hD : ℝ) = 1 := (nativeWinding_cast _ _).trans hVar
  refine ⟨hD, ?_⟩
  exact_mod_cast hz

#print axioms roundBoundary_closed
#print axioms roundBoundary_radius
#print axioms round_boundary_displacement_winding_one
end CannasHarness.Ch05RoundDiskBoundaryIndex

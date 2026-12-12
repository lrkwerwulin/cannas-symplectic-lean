import CannasHarness.Chapter05OrderedChordAngle

/-! Literal horizontal slit and ordinary polar coordinates. An outward
radial change cannot return an exterior point into this slit. No
Jordan domain, winding class, or planar separation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05LiteralSlitPolar
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle

def slitRadius (x : VectorPlane) : ℝ := ‖planeComplex x‖

theorem continuous_slitRadius : Continuous slitRadius := planeComplex.continuous.norm

def axisSlit : Set VectorPlane := {x | x.2 = 0 ∧ slitRadius x ≤ 1}

theorem axisSlit_closed : IsClosed axisSlit :=
  (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_slitRadius continuous_const)

theorem slitRadius_pos {x : VectorPlane} (hx : x ≠ 0) : 0 < slitRadius x :=
  norm_pos_iff.mpr (fun he => hx (planeComplex.injective (he.trans (map_zero planeComplex).symm)))

theorem zero_in_axisSlit : (0 : VectorPlane) ∈ axisSlit := by
  refine ⟨rfl,?_⟩
  simp [slitRadius]

theorem axisSlit_mem_iff (x : VectorPlane) :
    x ∈ axisSlit ↔ x.2 = 0 ∧ |x.1| ≤ 1 := by
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change ‖planeComplex x‖ ≤ 1 at hx
    rw [planeComplex,Complex.equivRealProdCLM_symm_apply,h,Complex.ofReal_zero,zero_mul,
      add_zero,Complex.norm_real,Real.norm_eq_abs] at hx
    exact hx
  · rintro ⟨h,hx⟩
    refine ⟨h,?_⟩
    change ‖planeComplex x‖ ≤ 1
    rw [planeComplex,Complex.equivRealProdCLM_symm_apply,h,Complex.ofReal_zero,zero_mul,
      add_zero,Complex.norm_real,Real.norm_eq_abs]
    exact hx

def polarRay (r : ℝ) (a : TurnCircle) : VectorPlane :=
  planeComplex.symm ((r : ℂ) * (turnCircleHomeomorph a : ℂ))

theorem continuous_polarRay {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} {a : X → TurnCircle} (hr : Continuous r) (ha : Continuous a) :
    Continuous (fun z => polarRay (r z) (a z)) :=
  planeComplex.symm.continuous.comp
    ((Complex.continuous_ofReal.comp hr).mul
      (continuous_subtype_val.comp (turnCircleHomeomorph.continuous.comp ha)))

theorem polarRay_radius {r : ℝ} (hr : 0 ≤ r) (a : TurnCircle) :
    slitRadius (polarRay r a) = r := by
  rw [slitRadius,polarRay,planeComplex.apply_symm_apply,norm_mul,Complex.norm_real,
      Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]

theorem polarRay_of_point (x : VectorPlane) (hx : x ≠ 0) :
    polarRay (slitRadius x) (planeAngle ⟨x,hx⟩) = x := by
  apply planeComplex.injective
  rw [polarRay,planeComplex.apply_symm_apply]
  change ((slitRadius x : ℝ) : ℂ) *
      (turnCircleHomeomorph (turnCircleHomeomorph.symm (unitDirection ⟨x,hx⟩)) : ℂ) = _
  rw [turnCircleHomeomorph.apply_symm_apply]
  change ((slitRadius x : ℝ) : ℂ) *
      (planeComplex x / (slitRadius x : ℂ)) = planeComplex x
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (slitRadius_pos hx).ne')

theorem polarRay_snd (r : ℝ) (a : TurnCircle) :
    (polarRay r a).2 = r * ((turnCircleHomeomorph a : ℂ)).im := by
  change (((r : ℂ) * (turnCircleHomeomorph a : ℂ))).im = _
  simp [Complex.mul_im]

theorem polarRay_outside_of_one_lt {r : ℝ} (hr : 1 < r) (a : TurnCircle) :
    polarRay r a ∉ axisSlit := by
  intro h
  exact (not_le_of_gt hr) ((polarRay_radius (by linarith) a) ▸ h.2)

theorem polarRay_outward_preserves_exterior {r R : ℝ} (hp : 0 < r) (hR : r ≤ R)
    (a : TurnCircle) (h : polarRay r a ∉ axisSlit) : polarRay R a ∉ axisSlit := by
  rintro ⟨hy,hx⟩
  have hRp : 0 < R := hp.trans_le hR
  have he : ((turnCircleHomeomorph a : ℂ)).im = 0 := by
    rw [polarRay_snd] at hy
    exact (mul_eq_zero.mp hy).resolve_left hRp.ne'
  have hle : R ≤ 1 := (polarRay_radius hRp.le a) ▸ hx
  apply h
  exact ⟨by rw [polarRay_snd,he,mul_zero],
    (polarRay_radius hp.le a).trans_le (hR.trans hle)⟩

def positionAngle (P : C(I,VectorPlane)) (h : ∀ t, P t ≠ 0) : C(I,TurnCircle) :=
  ⟨fun t => planeAngle ⟨P t,h t⟩,planeAngle.continuous.comp (P.continuous.subtype_mk h)⟩

def absoluteAngle (A : C(I,TurnCircle)) (a₀ : ℝ) : C(I,ℝ) :=
  ⟨fun t => relativePathAngle A t + a₀, (relativePathAngle A).continuous.add continuous_const⟩

theorem absoluteAngle_zero (A : C(I,TurnCircle)) (a₀ : ℝ) : absoluteAngle A a₀ 0 = a₀ := by
  change relativePathAngle A 0 + a₀ = a₀
  rw [relativePathAngle_zero,zero_add]

theorem absoluteAngle_projects (A : C(I,TurnCircle)) {a₀ : ℝ}
    (ha : (a₀ : TurnCircle) = A 0) (t : I) :
    ((absoluteAngle A a₀ t : ℝ) : TurnCircle) = A t := by
  change ((relativePathAngle A t + a₀ : ℝ) : TurnCircle) = A t
  rw [AddCircle.coe_add,relativePathAngle_projects,ha,sub_add_cancel]

theorem radius_and_absoluteAngle_recover (P : C(I,VectorPlane)) (h : ∀ t, P t ≠ 0)
    {a₀ : ℝ} (ha : (a₀ : TurnCircle) = positionAngle P h 0) (t : I) :
    polarRay (slitRadius (P t)) ((absoluteAngle (positionAngle P h) a₀ t : ℝ) : TurnCircle) =
      P t := by
  rw [absoluteAngle_projects _ ha]
  exact polarRay_of_point (P t) (h t)

abbrev SlitWithTip (a : VectorPlane) := {x : VectorPlane // x = a ∨ x ∉ axisSlit}

#print axioms axisSlit_mem_iff
#print axioms polarRay_outward_preserves_exterior
#print axioms radius_and_absoluteAngle_recover
end CannasHarness.Ch05LiteralSlitPolar

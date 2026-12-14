import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Group.Int.Units

/-! A necessary local geometric ingredient for HW23 #5. On a genuinely
orthogonal real-linear plane with an actual radian circle action, no
weight is supplied. Derive a signed integer weight from differentiation
and the actual period, and prove that off-center freeness forces ±1. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Complex Function Set
open scoped ComplexConjugate

namespace CannasHarness.Smooth.HW23ActualOrthogonalSurfaceWeight

abbrev RadianCircle := AddCircle (2 * Real.pi)

private theorem realOrthogonalPlane_columns (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    A I = I * A 1 ∨ A I = (-I) * A 1 := by
  let a := A 1
  let b := A I
  let c := b * conj a
  have ha : normSq a = 1 := by
    rw [normSq_eq_norm_sq,show ‖a‖ = ‖(1 : ℂ)‖ from A.norm_map 1]
    simp
  have hb : normSq b = 1 := by
    rw [normSq_eq_norm_sq,show ‖b‖ = ‖I‖ from A.norm_map I]
    simp
  have hba : normSq (b + a) = 2 := by
    calc
      normSq (b + a) = normSq (A (I + 1)) := by simp only [a,b,map_add]
      _ = normSq (I + 1) := by simp only [normSq_eq_norm_sq,A.norm_map]
      _ = 2 := by norm_num [normSq_add]
  have hcre : c.re = 0 := by
    rw [normSq_add,hb,ha] at hba
    change (b * conj a).re = 0
    linarith
  have hcn : normSq c = 1 := by simp [c,normSq_mul,normSq_conj,ha,hb]
  have hcim : c.im = 1 ∨ c.im = -1 := by
    apply sq_eq_one_iff.mp
    simpa [normSq_apply,hcre,pow_two] using hcn
  have hcb : c * a = b := by
    calc
      c * a = b * (a * conj a) := by dsimp [c]; ring
      _ = b := by rw [mul_conj,ha]; simp
  rcases hcim with hi | hi
  · left
    have hc : c = I := Complex.ext (by simpa using hcre) (by simpa using hi)
    exact hcb.symm.trans (congrArg (fun z => z * a) hc)
  · right
    have hc : c = -I := Complex.ext (by simpa using hcre) (by simpa using hi)
    exact hcb.symm.trans (congrArg (fun z => z * a) hc)

private theorem realOrthogonalPlane_formula (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (∀ z, A z = A 1 * z) ∨ (∀ z, A z = A 1 * conj z) := by
  have h (z : ℂ) : A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A I := by
    have he : z.re • (1 : ℂ) + z.im • I = z := by
      simp [Complex.real_smul]
    calc
      A z = A (z.re • (1 : ℂ) + z.im • I) := congrArg A he.symm
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  rcases realOrthogonalPlane_columns A with hc | hc
  · left
    intro z
    calc
      A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A I := h z
      _ = A 1 * ((z.re : ℂ) + (z.im : ℂ) * I) := by rw [hc]; ring
      _ = A 1 * z := congrArg (fun u => A 1 * u) (re_add_im z)
  · right
    intro z
    calc
      A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A I := h z
      _ = A 1 * conj ((z.re : ℂ) + (z.im : ℂ) * I) := by
        rw [hc,map_add,map_mul,conj_ofReal,conj_ofReal,conj_I]
        ring
      _ = A 1 * conj z := congrArg (fun u => A 1 * conj u) (re_add_im z)

/-- Every square of an actual real orthogonal plane map is complex linear. -/
private theorem realOrthogonalPlane_square (A : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    A (A z) = A (A 1) * z := by
  rcases realOrthogonalPlane_formula A with h | h
  · rw [h (A z),h z,h (A 1)]
    ring
  · calc
      A (A z) = A 1 * conj (A z) := h _
      _ = A 1 * conj (A 1) * z := by rw [h z,map_mul,conj_conj]; ring
      _ = A (A 1) * z := by rw [h (A 1)]

section Actual

variable [AddAction RadianCircle ℂ]
  (A : RadianCircle → ℂ ≃ₗᵢ[ℝ] ℂ)
  (hA : ∀ g z, A g z = g +ᵥ z)

include A hA in
/-- The actual action is multiplication by its value at 1. Since every
group element has a half, no orientation assumption is necessary. -/
theorem actualOrthogonalCirclePlane_complexLinear (g : RadianCircle) (z : ℂ) :
    g +ᵥ z = (g +ᵥ (1 : ℂ)) * z := by
  obtain ⟨t,ht⟩ := (show ∃ t : ℝ, (t : RadianCircle) = g from Quot.mk_surjective g)
  let u : RadianCircle := ((t / 2 : ℝ) : RadianCircle)
  have hu : u + u = g := by
    change ((t / 2 : ℝ) : RadianCircle) + ((t / 2 : ℝ) : RadianCircle) = g
    rw [← AddCircle.coe_add,show t / 2 + t / 2 = t by ring]
    exact ht
  rw [← hu,add_vadd,add_vadd,← hA u z,← hA u (A u z),← hA u (1 : ℂ),← hA u (A u 1)]
  exact realOrthogonalPlane_square (A u) z

def radianPlaneTimeCoefficient (t : ℝ) : ℂ :=
  (t : RadianCircle) +ᵥ (1 : ℂ)

theorem radianPlaneTimeCoefficient_zero :
    radianPlaneTimeCoefficient 0 = 1 := by
  unfold radianPlaneTimeCoefficient
  rw [AddCircle.coe_zero,zero_vadd]

theorem radianPlaneTimeCoefficient_period :
    radianPlaneTimeCoefficient (2 * Real.pi) = 1 := by
  unfold radianPlaneTimeCoefficient
  rw [AddCircle.coe_period,zero_vadd]

include A hA in
theorem radianPlaneTimeCoefficient_add (t s : ℝ) :
    radianPlaneTimeCoefficient (t+s) = radianPlaneTimeCoefficient t * radianPlaneTimeCoefficient s := by
  unfold radianPlaneTimeCoefficient
  rw [AddCircle.coe_add,add_vadd]
  exact actualOrthogonalCirclePlane_complexLinear A hA _ _

include A hA in
private theorem actualCoefficient_hasDerivAt {c : ℂ}
    (hd : HasDerivAt radianPlaneTimeCoefficient c 0) (t : ℝ) :
    HasDerivAt radianPlaneTimeCoefficient (radianPlaneTimeCoefficient t * c) t := by
  have hshift : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id t).sub_const t
  have h₁ : HasDerivAt (fun u : ℝ => radianPlaneTimeCoefficient (u-t)) c t := by
    simpa only [Function.comp_def,one_smul] using hd.scomp_of_eq t hshift (sub_self t).symm
  refine ((h₁.const_mul (radianPlaneTimeCoefficient t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ?_))
  change radianPlaneTimeCoefficient u = radianPlaneTimeCoefficient t * radianPlaneTimeCoefficient (u-t)
  rw [← radianPlaneTimeCoefficient_add A hA,show t + (u-t) = u by ring]

omit [AddAction RadianCircle ℂ] in
private theorem hasDerivAt_complexTimeExp (c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
      (Complex.exp (c * (t : ℂ)) * c) t := by
  have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM (1 : ℝ)) t
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa only [mul_one] using (hreal.const_mul c).cexp

include A hA in
/-- Differentiation of the actual action at zero determines its global
real-time coefficient. -/
theorem actualCoefficient_eq_cexp {c : ℂ}
    (hd : HasDerivAt radianPlaneTimeCoefficient c 0) (t : ℝ) :
    radianPlaneTimeCoefficient t = Complex.exp (c * (t : ℂ)) := by
  let v := fun u : ℝ => radianPlaneTimeCoefficient u * Complex.exp ((-c) * (u : ℂ))
  have hv (u : ℝ) : HasDerivAt v 0 u := by
    have hder := (actualCoefficient_hasDerivAt A hA hd u).mul (hasDerivAt_complexTimeExp (-c) u)
    have hz : radianPlaneTimeCoefficient u * c * Complex.exp (-c * (u : ℂ)) +
        radianPlaneTimeCoefficient u * (Complex.exp (-c * (u : ℂ)) * -c) = 0 := by ring
    change HasDerivAt v _ u at hder
    simpa only [hz] using hder
  have hv1 : v t = 1 := by
    rw [is_const_of_fderiv_eq_zero (fun u => (hv u).differentiableAt)
      (fun u => by simpa using (hv u).hasFDerivAt.fderiv) t 0]
    simp [v,radianPlaneTimeCoefficient_zero]
  have he := congrArg (fun z : ℂ => z * Complex.exp (c * (t : ℂ))) hv1
  change radianPlaneTimeCoefficient t * Complex.exp (-c * (t : ℂ)) *
    Complex.exp (c * (t : ℂ)) = 1 * Complex.exp (c * (t : ℂ)) at he
  rwa [mul_assoc,← Complex.exp_add,show -c * (t : ℂ) + c * (t : ℂ) = 0 by ring,
    Complex.exp_zero,mul_one,one_mul] at he

include A hA in
/-- The signed weight is an integer because the true radian period is
exactly the period used in the domain, not an assumed weight. -/
theorem actualOrthogonalCirclePlane_integerWeight {c : ℂ}
    (hd : HasDerivAt radianPlaneTimeCoefficient c 0) :
    ∃ n : ℤ, c = (n : ℂ) * I ∧ ∀ (t : ℝ) z,
      (t : RadianCircle) +ᵥ z = Complex.exp ((n : ℂ) * I * (t : ℂ)) * z := by
  have he : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
    (actualCoefficient_eq_cexp A hA hd _).symm.trans radianPlaneTimeCoefficient_period
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hT : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hc : c = (n : ℂ) * I := by
    apply mul_right_cancel₀ hT
    rw [hn]
    push_cast
    ring
  refine ⟨n,hc,?_⟩
  intro t z
  rw [actualOrthogonalCirclePlane_complexLinear A hA]
  change radianPlaneTimeCoefficient t * z = _
  rw [actualCoefficient_eq_cexp A hA hd,hc]

include A hA in
/-- Off-center freeness forces the actual positive or negative primitive
weight; neither orientation is assumed a priori. -/
theorem actualOrthogonalCirclePlane_free_signedWeight {c : ℂ}
    (hd : HasDerivAt radianPlaneTimeCoefficient c 0)
    (hfree : ∀ g : RadianCircle, g +ᵥ (1 : ℂ) = 1 → g = 0) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ c = (n : ℂ) * I ∧ ∀ (t : ℝ) z,
      (t : RadianCircle) +ᵥ z = Complex.exp ((n : ℂ) * I * (t : ℂ)) * z := by
  obtain ⟨n,hc,hn⟩ := actualOrthogonalCirclePlane_integerWeight A hA hd
  have hn0 : n ≠ 0 := by
    intro h
    have h₀ := hfree (Real.pi : RadianCircle) (by simpa [h] using hn Real.pi (1 : ℂ))
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hpi := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show Real.pi ∈ Ico 0 (2 * Real.pi) from ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩)).mp h₀
    exact Real.pi_ne_zero hpi
  let t := 2 * Real.pi / (n : ℝ)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hζ : (n : ℂ) * I * (t : ℂ) = ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    have hr : (n : ℝ) * t = 2 * Real.pi := by dsimp [t]; field_simp [hnr]
    have hrc : (n : ℂ) * (t : ℂ) = (2 * Real.pi : ℝ) := by exact_mod_cast hr
    calc
      (n : ℂ) * I * (t : ℂ) = ((n : ℂ) * (t : ℂ)) * I := by ring
      _ = _ := by rw [hrc]; push_cast; ring
  have hexp : Complex.exp (((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨1,rfl⟩
  have hg := hfree (t : RadianCircle) (by rw [hn t 1,hζ,hexp,one_mul])
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (p := 2 * Real.pi) (x := t)).mp hg
  rw [zsmul_eq_mul] at hm
  have hmul : (n : ℝ) * (m : ℝ) = 1 := by
    apply mul_right_cancel₀ Real.two_pi_pos.ne'
    calc
      (n : ℝ) * (m : ℝ) * (2 * Real.pi) = (n : ℝ) * t := by rw [mul_assoc,hm]
      _ = 1 * (2 * Real.pi) := by dsimp [t]; field_simp [hnr]
  have hmz : n*m=1 := by exact_mod_cast hmul
  exact ⟨n,Int.eq_one_or_neg_one_of_mul_eq_one hmz,hc,hn⟩

#print axioms actualOrthogonalCirclePlane_complexLinear
#print axioms actualCoefficient_eq_cexp
#print axioms actualOrthogonalCirclePlane_integerWeight
#print axioms actualOrthogonalCirclePlane_free_signedWeight

end Actual
end CannasHarness.Smooth.HW23ActualOrthogonalSurfaceWeight

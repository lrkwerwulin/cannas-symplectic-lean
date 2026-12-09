import CannasHarness.CodexAIGCChapter27SphereMomentImage
import CannasHarness.CodexAIGCChapter21SphereSmoothRotation

/-! §29.4 PDF196:b004: the literal cylinder with its two boundary circles
individually collapsed is the actual native rotating round sphere. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped Matrix Manifold
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum
abbrev HeightInterval := Set.Icc (-1:ℝ) 1

private theorem height_sq_le_one (h : HeightInterval) : h.1^2 ≤ 1 := by
  have he := (sq_le_sq₀ (abs_nonneg h.1) zero_le_one).mpr (abs_le.mpr h.2)
  simpa only [sq_abs,one_pow] using he

def heightMeridian (h : HeightInterval) : Sphere :=
  ⟨WithLp.toLp 2 ![Real.sqrt (1-h.1^2),0,h.1],by
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs,one_pow]
    change Real.sqrt (1-h.1^2)^2 + (0:ℝ)^2 + h.1^2 = 1
    rw [Real.sq_sqrt (sub_nonneg.mpr (height_sq_le_one h))]
    ring⟩

theorem heightMeridian_continuous : Continuous heightMeridian := by
  apply Continuous.subtype_mk
  apply Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.pow 2))
  · exact continuous_const
  · exact continuous_subtype_val

def cylinderMap (u : Circle × HeightInterval) : Sphere :=
  rotate u.1 (heightMeridian u.2)

theorem cylinderMap_continuous : Continuous cylinderMap :=
  rotate_contMDiff.continuous.comp (continuous_fst.prodMk (heightMeridian_continuous.comp continuous_snd))

theorem cylinderMap_height (u : Circle × HeightInterval) :
    (cylinderMap u).val 2 = u.2.1 := rfl

theorem cylinderMap_surjective : Function.Surjective cylinderMap := by
  intro x
  let h : HeightInterval := ⟨x.1 2,by
    change x.1 2 ∈ Set.Icc (-1:ℝ) 1
    rw [← range_height]
    exact mem_range_self x⟩
  have h' : x ∈ range (fun g : Circle => rotate g (heightMeridian h)) :=
    (range_rotate_eq_height (heightMeridian h)).symm ▸ rfl
  obtain ⟨g,hg⟩ := h'
  exact ⟨(g,h),hg⟩

def endCollapseSetoid : Setoid (Circle × HeightInterval) := Setoid.ker cylinderMap

theorem endCollapseSetoid_iff (u w : Circle × HeightInterval) :
    endCollapseSetoid.r u w ↔ u.2 = w.2 ∧ (u.1 = w.1 ∨ u.2.1 = -1 ∨ u.2.1 = 1) := by
  change cylinderMap u = cylinderMap w ↔ _
  obtain ⟨g,h⟩ := u
  obtain ⟨k,j⟩ := w
  have hr (t : HeightInterval) : Real.sqrt (1-t.1^2) = 0 ↔ t.1 = -1 ∨ t.1 = 1 := by
    rw [Real.sqrt_eq_zero (sub_nonneg.mpr (height_sq_le_one t))]
    constructor
    · intro he
      have hprod : (t.1+1)*(t.1-1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with hh | hh
      · left; linarith
      · right; linarith
    · rintro (hh | hh) <;> rw [hh] <;> norm_num
  constructor
  · intro he
    have hb : h=j := Subtype.ext (congrArg (fun x : Sphere => x.val 2) he)
    subst j
    refine ⟨rfl,?_⟩
    by_cases hz : Real.sqrt (1-h.1^2) = 0
    · exact Or.inr ((hr h).mp hz)
    · left
      have hre := congrArg (fun x : Sphere => x.val 0) he
      have him := congrArg (fun x : Sphere => x.val 1) he
      change (g:ℂ).re * Real.sqrt (1-h.1^2) - (g:ℂ).im*0 =
        (k:ℂ).re * Real.sqrt (1-h.1^2) - (k:ℂ).im*0 at hre
      change (g:ℂ).im * Real.sqrt (1-h.1^2) + (g:ℂ).re*0 =
        (k:ℂ).im * Real.sqrt (1-h.1^2) + (k:ℂ).re*0 at him
      apply Subtype.ext
      apply Complex.ext
      · simp only [mul_zero,sub_zero] at hre
        exact mul_right_cancel₀ hz hre
      · simp only [mul_zero,add_zero] at him
        exact mul_right_cancel₀ hz him
  · rintro ⟨rfl,rfl | hp⟩
    · rfl
    · have hzero := (hr h).mpr hp
      apply Subtype.ext
      ext i
      fin_cases i
      · change (g:ℂ).re*Real.sqrt (1-h.1^2) - (g:ℂ).im*0 =
          (k:ℂ).re*Real.sqrt (1-h.1^2) - (k:ℂ).im*0
        simp [hzero]
      · change (g:ℂ).im*Real.sqrt (1-h.1^2) + (g:ℂ).re*0 =
          (k:ℂ).im*Real.sqrt (1-h.1^2) + (k:ℂ).re*0
        simp [hzero]
      · rfl

def endCollapseHomeomorph : Quotient endCollapseSetoid ≃ₜ Sphere := by
  letI : CompactSpace HeightInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Quotient endCollapseSetoid → Sphere := Quotient.lift cylinderMap (fun _ _ h => h)
  have hb : Function.Bijective F := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b => exact fun h => Quotient.sound h
    · intro x
      obtain ⟨u,hu⟩ := cylinderMap_surjective x
      exact ⟨Quotient.mk _ u,hu⟩
  have hf : Continuous F := continuous_quot_lift _ cylinderMap_continuous
  exact (Equiv.ofBijective F hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem endCollapseHomeomorph_height (u : Circle × HeightInterval) :
    (endCollapseHomeomorph (Quotient.mk _ u)).val 2 = u.2.1 :=
  cylinderMap_height u

#print axioms endCollapseSetoid_iff
#print axioms endCollapseHomeomorph
#print axioms endCollapseHomeomorph_height
end CannasHarness.Smooth.Ch21SphereRotation

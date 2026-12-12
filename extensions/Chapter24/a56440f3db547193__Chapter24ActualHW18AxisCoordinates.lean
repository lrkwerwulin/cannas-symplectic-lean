import CannasHarness.Chapter24ActualHW18AxialSphereRotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Actual smooth azimuth-height coordinates on the two-pole complement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Metric TopologicalSpace
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance axisSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "IC" => 𝓡 1
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "JC" => 𝓘(ℝ,ℂ)
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ,ℝ)

def ambientCoord (i : Fin 3) : Ambient →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) i

def absoluteHorizontalCLM : Ambient →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ambientCoord 0).prod (ambientCoord 1))

@[simp] theorem absoluteHorizontalCLM_apply (x : Ambient) :
    absoluteHorizontalCLM x = horizontal x := rfl

def axialHeight (q : Sphere) : ℝ := ambientCoord 2 q.val

@[simp] theorem axialHeight_apply (q : Sphere) : axialHeight q = q.val 2 := rfl

theorem axialHeight_smooth : ContMDiff I JR ∞ axialHeight :=
  (ambientCoord 2).contDiff.contMDiff.comp
    (contMDiff_coe_sphere : ContMDiff I JA ∞ (Subtype.val : Sphere → Ambient))

theorem axialHorizontal_smooth : ContMDiff I JC ∞ (fun q : Sphere => horizontal q.val) := by
  change ContMDiff I JC ∞ (absoluteHorizontalCLM ∘ (Subtype.val : Sphere → Ambient))
  exact absoluteHorizontalCLM.contDiff.contMDiff.comp
    (contMDiff_coe_sphere : ContMDiff I JA ∞ (Subtype.val : Sphere → Ambient))

def AxialBand : Opens Sphere := ⟨{q | horizontal q.val ≠ 0},
  isOpen_ne_fun axialHorizontal_smooth.continuous continuous_const⟩

def AxialHeightDomain : Opens ℝ := ⟨Set.Ioo (-1) 1,isOpen_Ioo⟩

abbrev AxialCoordinates := Circle × ↥AxialHeightDomain

def axialRadius (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2)

theorem axialRadicand_positive (t : AxialHeightDomain) : 0 < 1 - t.val ^ 2 := by
  have ht : -1 < t.val ∧ t.val < 1 := t.property
  nlinarith [mul_pos (by linarith [ht.1] : 0 < (1 : ℝ) + t.val)
    (by linarith [ht.2] : 0 < (1 : ℝ) - t.val)]

theorem axialRadius_positive (t : AxialHeightDomain) : 0 < axialRadius t.val :=
  Real.sqrt_pos.2 (axialRadicand_positive t)

theorem axialRadius_sq (t : AxialHeightDomain) :
    axialRadius t.val ^ 2 = 1 - t.val ^ 2 :=
  Real.sq_sqrt (axialRadicand_positive t).le

theorem axialRadius_eq_horizontal_norm (q : Sphere) : axialRadius (axialHeight q) = ‖horizontal q.val‖ := by
  have hq : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.1 q.property
  have h := horizontal_norm_split q.val
  rw [hq,Complex.normSq_eq_norm_sq] at h
  have h' : 1 - (axialHeight q)^2 = ‖horizontal q.val‖^2 := by
    rw [axialHeight_apply]
    linarith
  rw [axialRadius,h',Real.sqrt_sq (norm_nonneg _)]

theorem axialHeight_in_domain (q : AxialBand) : axialHeight q.val ∈ AxialHeightDomain := by
  have hq : ‖q.val.val‖ = 1 := mem_sphere_zero_iff_norm.1 q.val.property
  have hq0 : horizontal q.val.val ≠ 0 := q.property
  have h := horizontal_norm_split q.val.val
  rw [hq,Complex.normSq_eq_norm_sq] at h
  have hp : 0 < ‖horizontal q.val.val‖ ^ 2 := pow_pos (norm_pos_iff.2 hq0) 2
  change -1 < q.val.val 2 ∧ q.val.val 2 < 1
  constructor <;> nlinarith

def bandHeight (q : AxialBand) : AxialHeightDomain := ⟨axialHeight q.val, axialHeight_in_domain q⟩

theorem bandHeight_smooth : ContMDiff I JR ∞ bandHeight := by
  apply (ContMDiff.subtypeVal_comp_iff AxialHeightDomain _).1
  exact axialHeight_smooth.comp contMDiff_subtype_val

theorem axialRadius_smooth : ContMDiff JR JR ∞ (fun t : AxialHeightDomain => axialRadius t.val) := by
  intro t
  apply contMDiffAt_subtype_iff.2
  have hf : ContDiff ℝ ∞ (fun z : ℝ => 1 - z^2) := contDiff_const.sub (contDiff_id.pow 2)
  exact (hf.contDiffAt.sqrt (axialRadicand_positive t).ne').contMDiffAt

def meridianAmbient (t : AxialHeightDomain) : Ambient :=
  WithLp.toLp 2 ![axialRadius t.val,0,t.val]

@[simp] theorem meridianAmbient_horizontal (t : AxialHeightDomain) :
    horizontal (meridianAmbient t) = (axialRadius t.val : ℂ) := rfl

@[simp] theorem meridianAmbient_height (t : AxialHeightDomain) :
    meridianAmbient t 2 = t.val := rfl

def bandMeridian (t : AxialHeightDomain) : Sphere :=
  ⟨meridianAmbient t, by
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hs : Complex.normSq (axialRadius t.val : ℂ) = axialRadius t.val ^ 2 := by
      simp [Complex.normSq_apply,pow_two]
    rw [horizontal_norm_split,meridianAmbient_horizontal,meridianAmbient_height,hs,axialRadius_sq]
    ring⟩

theorem bandMeridian_smooth : ContMDiff JR I ∞ bandMeridian := by
  apply ContMDiff.codRestrict_sphere
  let F : ℝ × ℝ → Ambient := fun p => WithLp.toLp 2 ![p.1,0,p.2]
  have h : ContDiff ℝ ∞ F := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_const
    · exact contDiff_snd
  have h' : ContMDiff ((JR).prod JR) JA ∞ F := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact h.contMDiff
  exact h'.comp (axialRadius_smooth.prodMk contMDiff_subtype_val)

theorem bandMeridian_height (t : AxialHeightDomain) : axialHeight (bandMeridian t) = t.val := rfl

def bandAzimuth (q : AxialBand) : Circle :=
  ⟨horizontal q.val.val / (axialRadius (axialHeight q.val) : ℂ),by
    change horizontal q.val.val / (axialRadius (axialHeight q.val) : ℂ) ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
      axialRadius_eq_horizontal_norm,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.2 (show horizontal q.val.val ≠ 0 from q.property))⟩

theorem bandAzimuth_smooth : ContMDiff I IC ∞ bandAzimuth := by
  apply ContMDiff.codRestrict_sphere
  have h : ContMDiff I JC ∞ (fun q : AxialBand => horizontal q.val.val) :=
    axialHorizontal_smooth.comp contMDiff_subtype_val
  have hr : ContMDiff I JR ∞ (fun q : AxialBand => axialRadius (axialHeight q.val)) :=
    axialRadius_smooth.comp bandHeight_smooth
  have hinv : ContMDiff I JR ∞ (fun q : AxialBand => (axialRadius (axialHeight q.val))⁻¹) :=
    hr.inv₀ (fun q => (axialRadius_positive (bandHeight q)).ne')
  have hinc : ContMDiff JR JC ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff.contMDiff
  have hMul : ContMDiff ((JC).prod JC) JC ∞ (fun p : ℂ × ℂ => p.1 * p.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact ((contDiff_fst.mul contDiff_snd) : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2)).contMDiff
  change ContMDiff I JC ∞ (fun q : AxialBand =>
    horizontal q.val.val / (axialRadius (axialHeight q.val) : ℂ))
  simp_rw [div_eq_mul_inv,← Complex.ofReal_inv]
  exact hMul.comp (h.prodMk (hinc.comp hinv))

def fromAxialCoordinates (p : AxialCoordinates) : AxialBand :=
  ⟨sphereTurn p.1 (bandMeridian p.2),by
    change horizontal (ambientTurn p.1 (meridianAmbient p.2)) ≠ 0
    rw [horizontal_turn,meridianAmbient_horizontal]
    exact mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (axialRadius_positive _).ne')⟩

def toAxialCoordinates (q : AxialBand) : AxialCoordinates := (bandAzimuth q,bandHeight q)

theorem fromAxialCoordinates_smooth : ContMDiff IP I ∞ fromAxialCoordinates := by
  apply (ContMDiff.subtypeVal_comp_iff AxialBand _).1
  exact sphereTurn_joint_smooth.comp (contMDiff_fst.prodMk (bandMeridian_smooth.comp contMDiff_snd))

theorem toAxialCoordinates_smooth : ContMDiff I IP ∞ toAxialCoordinates :=
  bandAzimuth_smooth.prodMk bandHeight_smooth

@[simp] theorem axialCoordinates_left (q : AxialBand) :
    fromAxialCoordinates (toAxialCoordinates q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply ambient_ext
  · change horizontal (ambientTurn (bandAzimuth q) (meridianAmbient (bandHeight q))) = horizontal q.val.val
    rw [horizontal_turn,meridianAmbient_horizontal]
    change horizontal q.val.val / (axialRadius (axialHeight q.val) : ℂ) *
      (axialRadius (axialHeight q.val) : ℂ) = horizontal q.val.val
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (axialRadius_positive (bandHeight q)).ne')
  · rfl

@[simp] theorem axialCoordinates_right (p : AxialCoordinates) :
    toAxialCoordinates (fromAxialCoordinates p) = p := by
  apply Prod.ext
  · apply Circle.ext
    change horizontal (ambientTurn p.1 (meridianAmbient p.2)) / (axialRadius p.2.val : ℂ) = (p.1 : ℂ)
    rw [horizontal_turn,meridianAmbient_horizontal]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (axialRadius_positive p.2).ne')
  · exact Subtype.ext rfl

def actualAxialBandDiffeomorph : AxialBand ≃ₘ⟮I,IP⟯ AxialCoordinates where
  toFun := toAxialCoordinates
  invFun := fromAxialCoordinates
  left_inv := axialCoordinates_left
  right_inv := axialCoordinates_right
  contMDiff_toFun := toAxialCoordinates_smooth
  contMDiff_invFun := fromAxialCoordinates_smooth

theorem actualMeridianGauge (g : Circle) (t : AxialHeightDomain) :
    (fromAxialCoordinates (g,t)).val = sphereTurn g (bandMeridian t) := rfl

theorem actualAxialBandDiffeomorph_turn (g : Circle) (q : AxialBand) :
    (fromAxialCoordinates (g * (toAxialCoordinates q).1,(toAxialCoordinates q).2)).val =
      sphereTurn g q.val := by
  rw [actualMeridianGauge,sphereTurn_mul]
  have h := congrArg Subtype.val (axialCoordinates_left q)
  rw [actualMeridianGauge] at h
  rw [h]

#print axioms actualAxialBandDiffeomorph
#print axioms actualAxialBandDiffeomorph_turn
end CannasHarness.Smooth.Ch24HW18

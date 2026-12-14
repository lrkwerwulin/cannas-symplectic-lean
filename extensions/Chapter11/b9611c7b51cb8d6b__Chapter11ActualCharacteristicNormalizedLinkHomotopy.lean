import CannasHarness.Chapter11ActualCharacteristicPuncturedLinearizationEstimate

/-! Actual continuous maps into the real norm-unit link. The homotopy
parameter and the positive radius vary jointly, with literal endpoints.
This does not identify the link's integer degree or use a stock degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Filter unitInterval
open scoped Topology

abbrev ActualSurfaceUnitLink := {v : ActualSurfaceCoord // ‖v‖ = 1}
abbrev ActualSurfaceLinkRadii (R : ℝ) := ↥(Ioc (0 : ℝ) R)
abbrev ActualSurfaceLinkFamily (R : ℝ) :=
  C(I × (ActualSurfaceLinkRadii R × ActualSurfaceUnitLink), ActualSurfaceUnitLink)

def actualSurfaceLinkNormalize (v : ActualSurfaceCoord) : ActualSurfaceCoord :=
  ‖v‖⁻¹ • v

theorem actual_surface_link_normalize_norm_one {v : ActualSurfaceCoord} (hn : v ≠ 0) :
    ‖actualSurfaceLinkNormalize v‖ = 1 := by
  rw [actualSurfaceLinkNormalize,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem actual_surface_link_normalize_pos_smul (v : ActualSurfaceCoord) {r : ℝ} (hr : 0<r) :
    actualSurfaceLinkNormalize (r • v) = actualSurfaceLinkNormalize v := by
  rw [actualSurfaceLinkNormalize,actualSurfaceLinkNormalize,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

theorem actual_characteristic_normalized_link_family_all_radii
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hW : ContinuousOn W U) (x : ActualSurfaceCoord)
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (R c : ℝ) (hc : 0<c)
    (hWindow : ∀ v : ActualSurfaceCoord, ‖v‖ ≤ R → x+v ∈ U)
    (hLower : ∀ (s : I) (v : ActualSurfaceCoord), ‖v‖ ≤ R →
      c * ‖v‖ ≤ ‖actualCharacteristicLinearizationBlend W x D s v‖) :
    ∃ H : ActualSurfaceLinkFamily R,
      (∀ (s : I) (r : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink),
        (H (s,(r,p)) : ActualSurfaceCoord) =
          actualSurfaceLinkNormalize (actualCharacteristicLinearizationBlend W x D s ((r : ℝ) • (p : ActualSurfaceCoord)))) ∧
      (∀ (r : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink),
        (H (0,(r,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (D (p : ActualSurfaceCoord))) ∧
      (∀ (r : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink),
        (H (1,(r,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r : ℝ) • (p : ActualSurfaceCoord)))) := by
  let P := I × (ActualSurfaceLinkRadii R × ActualSurfaceUnitLink)
  let v : P → ActualSurfaceCoord := fun z => (z.2.1 : ℝ) • (z.2.2 : ActualSurfaceCoord)
  let B : P → ActualSurfaceCoord := fun z => actualCharacteristicLinearizationBlend W x D z.1 (v z)
  have hvNorm (z : P) : ‖v z‖ = (z.2.1 : ℝ) := by
    change ‖(z.2.1 : ℝ) • (z.2.2 : ActualSurfaceCoord)‖ = (z.2.1 : ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos z.2.1.2.1,z.2.2.2,mul_one]
  have hvLe (z : P) : ‖v z‖ ≤ R := by
    rw [hvNorm]
    exact z.2.1.2.2
  have hBne (z : P) : B z ≠ 0 := by
    have hPos : 0 < c * ‖v z‖ := mul_pos hc (by rw [hvNorm]; exact z.2.1.2.1)
    exact norm_ne_zero_iff.mp (ne_of_gt (hPos.trans_le (hLower z.1 (v z) (hvLe z))))
  have hrC : Continuous (fun z : P => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hpC : Continuous (fun z : P => (z.2.2 : ActualSurfaceCoord)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hsC : Continuous (fun z : P => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hvC : Continuous v := hrC.smul hpC
  have hDV : Continuous (fun z => D (v z)) := D.continuous.comp hvC
  have hWC : Continuous (fun z => W (x+v z)) := hW.comp_continuous
    (continuous_const.add hvC) (fun z => hWindow (v z) (hvLe z))
  have hBC : Continuous B := hDV.add (hsC.smul (hWC.sub hDV))
  have hNorm : Continuous (fun z => actualSurfaceLinkNormalize (B z)) :=
    (((continuous_norm.comp hBC).inv₀ fun z => norm_ne_zero_iff.mpr (hBne z)).smul hBC)
  let H : ActualSurfaceLinkFamily R := ⟨fun z => ⟨actualSurfaceLinkNormalize (B z),
    actual_surface_link_normalize_norm_one (hBne z)⟩,hNorm.subtype_mk _⟩
  refine ⟨H,fun _ _ _ => rfl,?_,?_⟩
  · intro r p
    change actualSurfaceLinkNormalize (actualCharacteristicLinearizationBlend W x D 0 ((r : ℝ) •
      (p : ActualSurfaceCoord))) = _
    rw [actual_characteristic_linearization_blend_at_zero,map_smul,
      actual_surface_link_normalize_pos_smul _ r.2.1]
  · intro r p
    change actualSurfaceLinkNormalize (actualCharacteristicLinearizationBlend W x D 1 ((r : ℝ) •
      (p : ActualSurfaceCoord))) = _
    rw [actual_characteristic_linearization_blend_at_one]

def actualSurfaceLinkRadiusSegment {R : ℝ} (r₀ r₁ : ActualSurfaceLinkRadii R) :
    C(I, ActualSurfaceLinkRadii R) := by
  let f : I → ℝ := fun a => (1-(a : ℝ))*(r₀ : ℝ) + (a : ℝ)*(r₁ : ℝ)
  have hf (a : I) : f a ∈ Ioc (0 : ℝ) R := by
    change 0 < f a ∧ f a ≤ R
    have hN : 0 ≤ 1-(a : ℝ) := sub_nonneg.mpr a.2.2
    constructor
    · by_cases h : (a : ℝ) = 0
      · change 0 < (1-(a : ℝ))*(r₀ : ℝ) + (a : ℝ)*(r₁ : ℝ)
        rw [h,sub_zero,one_mul,zero_mul,add_zero]
        exact r₀.2.1
      · have ha : 0<(a : ℝ) := lt_of_le_of_ne a.2.1 (Ne.symm h)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hN r₀.2.1.le) (mul_pos ha r₁.2.1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left r₀.2.2 hN)
        (mul_le_mul_of_nonneg_left r₁.2.2 a.2.1)
      exact h.trans_eq (by ring)
  have hfC : Continuous f :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  exact ⟨fun a => ⟨f a,hf a⟩,hfC.subtype_mk _⟩

theorem actual_surface_link_radius_segment_zero {R : ℝ} (r₀ r₁ : ActualSurfaceLinkRadii R) :
    actualSurfaceLinkRadiusSegment r₀ r₁ 0 = r₀ := by
  apply Subtype.ext
  change (1-(0 : ℝ))*(r₀ : ℝ) + (0 : ℝ)*(r₁ : ℝ) = (r₀ : ℝ)
  rw [sub_zero,one_mul,zero_mul,add_zero]

theorem actual_surface_link_radius_segment_one {R : ℝ} (r₀ r₁ : ActualSurfaceLinkRadii R) :
    actualSurfaceLinkRadiusSegment r₀ r₁ 1 = r₁ := by
  apply Subtype.ext
  change (1-(1 : ℝ))*(r₀ : ℝ) + (1 : ℝ)*(r₁ : ℝ) = (r₁ : ℝ)
  rw [sub_self,one_mul,zero_mul,zero_add]

def actualSurfaceNormalizedLinkRadiusHomotopy {R : ℝ} (H : ActualSurfaceLinkFamily R)
    (r₀ r₁ : ActualSurfaceLinkRadii R) : C(I × ActualSurfaceUnitLink, ActualSurfaceUnitLink) :=
  H.comp ⟨fun z => (1,(actualSurfaceLinkRadiusSegment r₀ r₁ z.1,z.2)),
    continuous_const.prodMk (((actualSurfaceLinkRadiusSegment r₀ r₁).continuous.comp continuous_fst).prodMk
      continuous_snd)⟩

theorem actual_surface_normalized_link_radius_homotopy_literal_endpoints
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {x : ActualSurfaceCoord} {R : ℝ}
    (H : ActualSurfaceLinkFamily R)
    (hEnd : ∀ (r : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink),
      (H (1,(r,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r : ℝ) • (p : ActualSurfaceCoord))))
    (r₀ r₁ : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink) :
    let J := actualSurfaceNormalizedLinkRadiusHomotopy H r₀ r₁
    (J (0,p) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r₀ : ℝ) • (p : ActualSurfaceCoord))) ∧
    (J (1,p) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r₁ : ℝ) • (p : ActualSurfaceCoord))) := by
  constructor
  · change (H (1,(actualSurfaceLinkRadiusSegment r₀ r₁ 0,p)) : ActualSurfaceCoord) = _
    rw [actual_surface_link_radius_segment_zero]
    exact hEnd r₀ p
  · change (H (1,(actualSurfaceLinkRadiusSegment r₀ r₁ 1,p)) : ActualSurfaceCoord) = _
    rw [actual_surface_link_radius_segment_one]
    exact hEnd r₁ p

#print axioms actual_surface_link_normalize_norm_one
#print axioms actual_surface_link_normalize_pos_smul
#print axioms actual_characteristic_normalized_link_family_all_radii
#print axioms actualSurfaceLinkRadiusSegment
#print axioms actual_surface_normalized_link_radius_homotopy_literal_endpoints
end CannasHarness.Smooth.Ch11ActualS3NativeTangent

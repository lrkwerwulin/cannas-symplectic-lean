import CannasHarness.Chapter05RealTentCutSlide
import Mathlib.Topology.MetricSpace.Thickening

/-! The explicit two-dimensional cut isotopy. The real cut position
varies with a vertical tent and with time, so the actual ambient
homeomorphisms are compactly supported in a thin rectangle in the
prescribed open neighborhood, with an explicit inverse each time. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05SupportedAxisCutIsotopy
open Set Function Topology Metric unitInterval
open Ch05LiteralStripPlaneExtension Ch05RealTentCutSlide

def horizontalAxis (x : ℝ) : Plane := (x,0)
def horizontalArc (a b : ℝ) : Set Plane := horizontalAxis '' Icc a b

theorem continuous_horizontalAxis : Continuous horizontalAxis := continuous_id.prodMk continuous_const

private def verticalWeight (ε y : ℝ) : ℝ := max 0 (1 - |y| / ε)

private theorem verticalWeight_nonneg (ε y : ℝ) : 0 ≤ verticalWeight ε y := le_max_left _ _

private theorem verticalWeight_le_one {ε : ℝ} (hε : 0 < ε) (y : ℝ) : verticalWeight ε y ≤ 1 := by
  apply max_le zero_le_one
  exact sub_le_self _ (div_nonneg (abs_nonneg _) hε.le)

private theorem verticalWeight_zero (ε : ℝ) : verticalWeight ε 0 = 1 := by simp [verticalWeight]

private theorem verticalWeight_off {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) : verticalWeight ε y = 0 :=
  max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa using hy)))

private theorem continuous_verticalWeight (ε : ℝ) : Continuous (verticalWeight ε) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const ε))

def slideBlend (ε c a : ℝ) (v : I × Plane) : ℝ :=
  (1 - (v.1 : ℝ) * verticalWeight ε v.2.2) * c + ((v.1 : ℝ) * verticalWeight ε v.2.2) * a

private theorem continuous_slideBlend (ε c a : ℝ) : Continuous (slideBlend ε c a) := by
  let W : I × Plane → ℝ := fun v => (v.1 : ℝ) * verticalWeight ε v.2.2
  have hW : Continuous W := (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_verticalWeight ε).comp (continuous_snd.comp continuous_snd))
  exact ((continuous_const.sub hW).mul continuous_const).add (hW.mul continuous_const)

private theorem slideBlend_mem {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) (v : I × Plane) :
    slideBlend ε c a v ∈ Ioo l r := by
  let k := (v.1 : ℝ) * verticalWeight ε v.2.2
  have hk₀ : 0 ≤ k := mul_nonneg v.1.2.1 (verticalWeight_nonneg _ _)
  have hk₁ : k ≤ 1 := (mul_le_mul_of_nonneg_left (verticalWeight_le_one hε _) v.1.2.1).trans
    (by simpa using v.1.2.2)
  change (1-k) * c + k * a ∈ Ioo l r
  exact (convex_Ioo l r) hc ha (sub_nonneg.mpr hk₁) hk₀ (sub_add_cancel _ _)

private theorem slideBlend_zero_time (ε c a : ℝ) (p : Plane) : slideBlend ε c a (0,p) = c := by
  change (1 - (0 : ℝ) * verticalWeight ε p.2) * c + (0 * verticalWeight ε p.2) * a = c
  simp

private theorem slideBlend_one_axis (ε c a x : ℝ) : slideBlend ε c a (1,horizontalAxis x) = a := by
  change (1 - (1 : ℝ) * verticalWeight ε 0) * c + (1 * verticalWeight ε 0) * a = a
  simp only [verticalWeight_zero, one_mul, sub_self, zero_mul, zero_add]

private theorem slideBlend_off_height {ε : ℝ} (hε : 0 < ε) (c a : ℝ) (v : I × Plane)
    (hv : ε ≤ |v.2.2|) : slideBlend ε c a v = c := by
  rw [slideBlend, verticalWeight_off hε hv, mul_zero, sub_zero, one_mul, zero_mul, add_zero]

def supportedPlaneAxisSlide {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) (t : I) : Plane ≃ₜ Plane where
  toFun p := (cutSlide l c r (slideBlend ε c a (t,p)) p.1,p.2)
  invFun p := (cutSlide l (slideBlend ε c a (t,p)) r c p.1,p.2)
  left_inv p := by
    have hm := slideBlend_mem hε hc ha (t,p)
    apply Prod.ext
    · change cutSlide l (slideBlend ε c a (t,(cutSlide l c r (slideBlend ε c a (t,p)) p.1,p.2)))
        r c (cutSlide l c r (slideBlend ε c a (t,p)) p.1) = p.1
      change cutSlide l (slideBlend ε c a (t,p)) r c
        (cutSlide l c r (slideBlend ε c a (t,p)) p.1) = p.1
      exact cutSlide_inverse hc hm p.1
    · rfl
  right_inv p := by
    have hm := slideBlend_mem hε hc ha (t,p)
    apply Prod.ext
    · change cutSlide l c r (slideBlend ε c a (t,p))
        (cutSlide l (slideBlend ε c a (t,p)) r c p.1) = p.1
      exact cutSlide_inverse hm hc p.1
    · rfl
  continuous_toFun :=
    (continuous_cutSlide_family l r continuous_const
      ((continuous_slideBlend ε c a).comp (continuous_const.prodMk continuous_id)) continuous_fst
      (fun _ => hc)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_cutSlide_family l r
      ((continuous_slideBlend ε c a).comp (continuous_const.prodMk continuous_id))
      continuous_const continuous_fst (fun p => slideBlend_mem hε hc ha (t,p))).prodMk continuous_snd

theorem continuous_supportedPlaneAxisSlide {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) :
    Continuous (fun v : I × Plane => supportedPlaneAxisSlide hε hc ha v.1 v.2) :=
  (continuous_cutSlide_family l r continuous_const (continuous_slideBlend ε c a)
    (continuous_fst.comp continuous_snd) (fun _ => hc)).prodMk (continuous_snd.comp continuous_snd)

theorem continuous_supportedPlaneAxisSlide_inverse {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) :
    Continuous (fun v : I × Plane => (supportedPlaneAxisSlide hε hc ha v.1).symm v.2) :=
  (continuous_cutSlide_family l r (continuous_slideBlend ε c a) continuous_const
    (continuous_fst.comp continuous_snd) (fun v => slideBlend_mem hε hc ha v)).prodMk
      (continuous_snd.comp continuous_snd)

theorem supportedPlaneAxisSlide_zero {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) (p : Plane) :
    supportedPlaneAxisSlide hε hc ha 0 p = p := by
  apply Prod.ext
  · change cutSlide l c r (slideBlend ε c a (0,p)) p.1 = p.1
    rw [slideBlend_zero_time, cutSlide_self]
  · rfl

def closedSupportBox (l r ε : ℝ) : Set Plane := Icc l r ×ˢ Icc (-ε) ε

theorem closedSupportBox_compact (l r ε : ℝ) : IsCompact (closedSupportBox l r ε) :=
  isCompact_Icc.prod isCompact_Icc

theorem supportedPlaneAxisSlide_fixed_off_box {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) (t : I) (p : Plane)
    (hp : p ∉ closedSupportBox l r ε) : supportedPlaneAxisSlide hε hc ha t p = p := by
  apply Prod.ext
  · change cutSlide l c r (slideBlend ε c a (t,p)) p.1 = p.1
    by_cases hl : p.1 ≤ l
    · exact cutSlide_fixed_left hc.1 hl
    by_cases hr : r ≤ p.1
    · exact cutSlide_fixed_right hc.2 hr
    have hy : ε ≤ |p.2| := by
      by_contra hn
      have hm := abs_lt.mp (lt_of_not_ge hn)
      exact hp ⟨⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩,⟨hm.1.le,hm.2.le⟩⟩
    rw [slideBlend_off_height hε c a _ hy, cutSlide_self]
  · rfl

theorem supportedPlaneAxisSlide_one_at_axis {ε l c r a : ℝ} (hε : 0 < ε)
    (hc : c ∈ Ioo l r) (ha : a ∈ Ioo l r) (x : ℝ) :
    supportedPlaneAxisSlide hε hc ha 1 (horizontalAxis x) = horizontalAxis (cutSlide l c r a x) := by
  apply Prod.ext
  · change cutSlide l c r (slideBlend ε c a (1,horizontalAxis x)) x = _
    rw [slideBlend_one_axis]
    rfl
  · rfl

private theorem axis_support_box_subset_open {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    {U : Set Plane} (ho : IsOpen U) (hU : horizontalArc a c ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ c + ε < b ∧ closedSupportBox (a - ε) (c + ε) ε ⊆ U := by
  have hC : IsCompact (horizontalArc a c) := isCompact_Icc.image continuous_horizontalAxis
  obtain ⟨δ,hδ,hV⟩ := hC.exists_thickening_subset_open ho hU
  let ε := min (δ / 2) ((b-c)/2)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hε₁ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε₂ : c + ε < b := by
    have h := min_le_right (δ/2) ((b-c)/2)
    change ε ≤ (b-c)/2 at h
    linarith
  refine ⟨ε,hε,hε₂,?_⟩
  intro p hp
  apply hV
  let x : ℝ := projIcc a c hac p.1
  have hx : x ∈ Icc a c := (projIcc a c hac p.1).2
  apply mem_thickening_iff.mpr
  refine ⟨horizontalAxis x,⟨x,hx,rfl⟩,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  change |p.1 - x| < δ ∧ |p.2 - 0| < δ
  refine ⟨?_, ?_⟩
  · by_cases hl : p.1 ≤ a
    · have he : x = a := congrArg Subtype.val (projIcc_of_le_left hac hl)
      rw [he, abs_of_nonpos (sub_nonpos.mpr hl)]
      exact (show - (p.1 - a) ≤ ε from by linarith [hp.1.1]).trans_lt hε₁
    · by_cases hr : c ≤ p.1
      · have he : x = c := congrArg Subtype.val (projIcc_of_right_le hac hr)
        rw [he, abs_of_nonneg (sub_nonneg.mpr hr)]
        exact (show p.1 - c ≤ ε from by linarith [hp.1.2]).trans_lt hε₁
      · have he : x = p.1 := congrArg Subtype.val
          (projIcc_of_mem hac ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩)
        rw [he, sub_self, abs_zero]
        exact hδ
  · rw [sub_zero]
    exact (abs_le.mpr hp.2).trans_lt hε₁

/-- Construct the actual rectangularly supported shrink/extension,
sending the terminal subarc [c,b] to [a,b] by moving the cut c to a.
Its support lies in the given neighborhood of [a,c], for any a ≤ c. -/
theorem actual_supported_horizontal_extension {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    {U : Set Plane} (ho : IsOpen U) (hU : horizontalArc a c ⊆ U) :
    ∃ (K : Set Plane) (H : I → Plane ≃ₜ Plane), IsCompact K ∧ K ⊆ U ∧
      Continuous (fun v : I × Plane => H v.1 v.2) ∧
      Continuous (fun v : I × Plane => (H v.1).symm v.2) ∧
      (∀ p, H 0 p = p) ∧ (∀ t p, p ∉ K → H t p = p) ∧
      H 1 (horizontalAxis c) = horizontalAxis a ∧
      H 1 '' horizontalArc c b = horizontalArc a b := by
  obtain ⟨ε,hε,hεb,hBox⟩ := axis_support_box_subset_open hac hcb ho hU
  let l := a - ε
  let r := c + ε
  have hc : c ∈ Ioo l r := ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩
  have ha : a ∈ Ioo l r := ⟨by dsimp [l]; linarith, hac.trans_lt hc.2⟩
  let H : I → Plane ≃ₜ Plane := supportedPlaneAxisSlide hε hc ha
  refine ⟨closedSupportBox l r ε,H,closedSupportBox_compact _ _ _,hBox,
    continuous_supportedPlaneAxisSlide hε hc ha,continuous_supportedPlaneAxisSlide_inverse hε hc ha,
    supportedPlaneAxisSlide_zero hε hc ha,
    supportedPlaneAxisSlide_fixed_off_box hε hc ha,?_ ,?_⟩
  · rw [show H 1 (horizontalAxis c) = _ from supportedPlaneAxisSlide_one_at_axis hε hc ha c,
      cutSlide_moves_cut hc.1 hc.2]
  · change H 1 '' (horizontalAxis '' Icc c b) = horizontalAxis '' Icc a b
    rw [← Set.image_comp]
    have he : H 1 ∘ horizontalAxis = horizontalAxis ∘ cutSlide l c r a :=
      funext (supportedPlaneAxisSlide_one_at_axis hε hc ha)
    rw [he, Set.image_comp, cutSlide_image_Icc hc ha, cutSlide_moves_cut hc.1 hc.2,
      cutSlide_fixed_right hc.2 hεb.le]

#print axioms continuous_supportedPlaneAxisSlide
#print axioms continuous_supportedPlaneAxisSlide_inverse
#print axioms supportedPlaneAxisSlide_fixed_off_box
#print axioms actual_supported_horizontal_extension
end CannasHarness.Ch05SupportedAxisCutIsotopy

import CannasHarness.CodexAIGCChapter05BilliardTwist
import Mathlib.Analysis.Convex.Strict
import Mathlib.Tactic.Module

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set
namespace CannasHarness.Smooth.Ch05Billiard

/-- The non-grazing chord domain in the lifted local coordinates of §5.2.
It records collision avoidance and transversality at both actual endpoints. -/
def transverseChordDomain (χ : ℝ → Plane) : Set (ℝ × ℝ) :=
  {p | χ p.1 ≠ χ p.2 ∧
    chordDet (chord χ p.1 p.2) (deriv χ p.1) ≠ 0 ∧
    chordDet (chord χ p.1 p.2) (deriv χ p.2) ≠ 0}

theorem isOpen_transverseChordDomain (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ) :
    IsOpen (transverseChordDomain χ) := by
  let e := ContinuousLinearMap.apply ℝ Plane (1 : ℝ)
  have hder : Continuous (deriv χ) :=
    e.continuous.comp (hχ.fderiv_right (m := ∞) (by simp)).continuous
  have hd : Continuous (fun p : ℝ × ℝ ↦ chord χ p.1 p.2) :=
    (hχ.continuous.comp continuous_snd).sub (hχ.continuous.comp continuous_fst)
  have hC (g : ℝ × ℝ → Plane) (hg : Continuous g) :
      Continuous (fun p : ℝ × ℝ ↦ chordDet (chord χ p.1 p.2) (g p)) := by
    have hproj (i : Fin 2) : Continuous (fun p : Plane ↦ p i) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
    exact (((hproj 0).comp hd).mul ((hproj 1).comp hg)).sub
      (((hproj 1).comp hd).mul ((hproj 0).comp hg))
  change IsOpen (chordDomain χ ∩ ({p | chordDet (chord χ p.1 p.2) (deriv χ p.1) ≠ 0} ∩
    {p | chordDet (chord χ p.1 p.2) (deriv χ p.2) ≠ 0}))
  exact (isOpen_chordDomain χ hχ.continuous).inter
     ((isOpen_ne_fun (hC _ (hder.comp continuous_fst)) continuous_const).inter
      (isOpen_ne_fun (hC _ (hder.comp continuous_snd)) continuous_const))

/-- Local real lift of the open annulus phase condition (-1<v<1). -/
def phaseStrip : Set Phase := {q | |q.2 1| < 1}

theorem isOpen_phaseStrip : IsOpen phaseStrip := by
  let e := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  exact isOpen_lt (continuous_abs.comp (e.continuous.comp continuous_snd)) continuous_const

/-- A transverse unit tangent has strictly subunit projection onto the
nonzero unit chord, not merely a closed-grazing inequality. -/
theorem chordComponent_abs_lt_one (χ : ℝ → Plane) (x y : ℝ) (a : Plane)
    (hxy : χ x ≠ χ y) (ha : ‖a‖ = 1) (ht : chordDet (chord χ x y) a ≠ 0) :
    |ch05ChordComponent χ x y a| < 1 := by
  let d := chord χ x y
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hG := det_product_eq_gram d a a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, one_pow, one_mul] at hG
  have hpos : 0 < (chordDet d a) ^ 2 := sq_pos_of_ne_zero ht
  have hs : ⟪d,a⟫_ℝ ^ 2 < ‖d‖ ^ 2 := by nlinarith only [hG,hpos]
  have hb : |⟪d,a⟫_ℝ| < ‖d‖ :=
    (sq_lt_sq₀ (abs_nonneg _) hd.le).mp (by rwa [sq_abs])
  change |⟪d,a⟫_ℝ / ‖χ x - χ y‖| < 1
  rw [norm_sub_rev (χ x) (χ y), abs_div, abs_of_nonneg (norm_nonneg _)]
  change |⟪d,a⟫_ℝ| / ‖d‖ < 1
  exact (div_lt_iff₀ hd).2 (by simpa only [one_mul] using hb)

theorem left_right_projections_in_phaseStrip (χ : ℝ → Plane) (hχ : ContDiff ℝ ∞ χ)
    (hu : ∀ x : ℝ, ‖deriv χ x‖ = 1) (p : ℝ × ℝ) (hp : p ∈ transverseChordDomain χ) :
    generatingLeftProjection (negativeLength χ) p ∈ phaseStrip ∧
      generatingRightProjection (negativeLength χ) p ∈ phaseStrip := by
  rcases p with ⟨x,y⟩
  change |generatingCoordinateLeft (negativeLength χ) (x,y) 1| < 1 ∧
    |(-generatingCoordinateRight (negativeLength χ) (x,y)) 1| < 1
  rw [generatingCoordinateLeft_apply_one χ hχ x y hp.1,
    generatingCoordinateRight_neg_apply_one χ hχ x y hp.1]
  exact ⟨chordComponent_abs_lt_one χ x y _ hp.1 (hu x) hp.2.1,
    chordComponent_abs_lt_one χ x y _ hp.1 (hu y) hp.2.2⟩

def unitChord (χ : ℝ → Plane) (x y : ℝ) : Plane :=
  ‖chord χ x y‖⁻¹ • chord χ x y

theorem unitChord_norm (χ : ℝ → Plane) (x y : ℝ) (hxy : χ x ≠ χ y) :
    ‖unitChord χ x y‖ = 1 := by
  have hd : 0 < ‖chord χ x y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  rw [unitChord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  exact inv_mul_cancel₀ hd.ne'

/-- Actual signed speed expressed via the original unit chord. -/
theorem chordComponent_eq_inner_unitChord (χ : ℝ → Plane) (x y : ℝ) (a : Plane) :
    ch05ChordComponent χ x y a = ⟪unitChord χ x y,a⟫_ℝ := by
  unfold ch05ChordComponent unitChord
  rw [real_inner_smul_left, norm_sub_rev (χ x) (χ y), div_eq_mul_inv, mul_comm]
  rfl

/-- Euclidean reflection in the line of the actual unit tangent. -/
def specularReflect (a u : Plane) : Plane := (2 * ⟪u,a⟫_ℝ) • a - u

theorem specularReflect_tangential (a u : Plane) (ha : ‖a‖ = 1) :
    ⟪specularReflect a u,a⟫_ℝ = ⟪u,a⟫_ℝ := by
  rw [specularReflect, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ha, one_pow, mul_one]
  ring

theorem specularReflect_normal (a u : Plane) :
    chordDet (specularReflect a u) a = -chordDet u a := by
  simp only [specularReflect, chordDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem specularReflect_norm (a u : Plane) (ha : ‖a‖ = 1) :
    ‖specularReflect a u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hh : ⟪a,u⟫_ℝ = ⟪u,a⟫_ℝ := real_inner_comm u a
  have hOne : ⟪a,a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,ha,one_pow]
  simp only [specularReflect, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hh, hOne]
  ring

/-- For a specified chord inside a closed strictly convex table, the
arrival is its first positive boundary hit. This proves the first-hit
property of the already specified pair, not existence for all directions. -/
theorem chosenChord_is_firstHit (K : Set Plane) (hK : IsClosed K) (hconv : StrictConvex ℝ K)
    (χ : ℝ → Plane) (x y : ℝ) (hxy : χ x ≠ χ y)
    (hx : χ x ∈ frontier K) (hy : χ y ∈ frontier K) :
    let L := ‖chord χ x y‖
    let path := fun t : ℝ ↦ χ x + t • unitChord χ x y
    0 < L ∧ path L = χ y ∧ path L ∈ frontier K ∧
      (∀ t ∈ Ioo 0 L, path t ∈ interior K ∧ path t ∉ frontier K) := by
  let L := ‖chord χ x y‖
  let path := fun t : ℝ ↦ χ x + t • unitChord χ x y
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hend : path L = χ y := by
    change χ x + L • (L⁻¹ • chord χ x y) = χ y
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, chord]
    abel
  refine ⟨hL,hend,?_,?_⟩
  · change path L ∈ frontier K
    exact hend.symm ▸ hy
  intro t ht
  have hz : t/L ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hL,(div_lt_iff₀ hL).mpr (by simpa using ht.2)⟩
  have hxK : χ x ∈ K := hK.closure_eq ▸ frontier_subset_closure hx
  have hyK : χ y ∈ K := hK.closure_eq ▸ frontier_subset_closure hy
  have hSeg : path t = AffineMap.lineMap (χ x) (χ y) (t/L) := by
    change χ x + t • (L⁻¹ • chord χ x y) = _
    rw [AffineMap.lineMap_apply_module, smul_smul, ← div_eq_mul_inv, chord]
    module
  have hi : path t ∈ interior K := by
    rw [hSeg]
    exact hconv.openSegment_subset hxK hyK hxy (lineMap_mem_openSegment ℝ _ _ hz)
  exact ⟨hi,fun hf ↦ Set.disjoint_left.mp disjoint_interior_frontier hi hf⟩

end CannasHarness.Smooth.Ch05Billiard

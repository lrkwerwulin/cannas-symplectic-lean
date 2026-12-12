import CannasHarness.Chapter05FundamentalRectangleBoundaryTrace

/-! Positive homotheties about the actual strip center carry the genuine
four-side traversal to the corresponding smaller oriented rectangle.
They stay in the original rectangle, avoid the center off that center,
and give explicit arbitrarily small metric bounds. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05NativeRectangleShrink
open Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05AnnulusUniqueLiftZero Ch05FundamentalRectangleBoundaryTrace

def shrinkFrom (c : ClosedStrip) (z : I × ClosedStrip) : ClosedStrip :=
  (mixReal c.1 z.2.1 z.1, mixRadius c.2 z.2.2 z.1)

theorem continuous_shrinkFrom (c : ClosedStrip) : Continuous (shrinkFrom c) :=
  (mixReal_continuous continuous_const (continuous_fst.comp continuous_snd) continuous_fst).prodMk
    ((mixReal_continuous continuous_const
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_fst).subtype_mk _)

theorem continuous_shrinkFrom_fixed_scale (c : ClosedStrip) (s : I) :
    Continuous (fun p : ClosedStrip => shrinkFrom c (s, p)) :=
  (continuous_shrinkFrom c).comp (continuous_const.prodMk continuous_id)

@[simp] theorem shrinkFrom_one (c p : ClosedStrip) : shrinkFrom c (1, p) = p :=
  Prod.ext (mixReal_one _ _) (mixRadius_one _ _)

theorem shrinkFrom_in_fundamental {a : ℝ} {c p : ClosedStrip}
    (hc : c ∈ fundamentalRectangle a) (hp : p ∈ fundamentalRectangle a) (s : I) :
    shrinkFrom c (s, p) ∈ fundamentalRectangle a :=
  mixReal_bounds hc hp s

private theorem mixReal_strict_of_left {a b x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Icc a b) {s : I} (hs : (s : ℝ) < 1) :
    mixReal x y s ∈ Ioo a b := by
  have h₀ : 0 ≤ (s : ℝ) := s.2.1
  have h₁ : 0 < 1 - (s : ℝ) := sub_pos.mpr hs
  refine ⟨?_, ?_⟩
  · calc
      a = (1 - (s : ℝ)) * a + (s : ℝ) * a := by ring
      _ < mixReal x y s := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hx.1 h₁) (mul_le_mul_of_nonneg_left hy.1 h₀)
  · calc
      mixReal x y s < (1 - (s : ℝ)) * b + (s : ℝ) * b :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 h₁)
          (mul_le_mul_of_nonneg_left hy.2 h₀)
      _ = b := by ring

theorem shrinkFrom_strict_fundamental {a : ℝ} {c p : ClosedStrip}
    (hc : c.1 ∈ Ioo a (a + 1)) (hp : p ∈ fundamentalRectangle a) {s : I}
    (hs : (s : ℝ) < 1) : (shrinkFrom c (s, p)).1 ∈ Ioo a (a + 1) :=
  mixReal_strict_of_left hc hp hs

theorem shrinkFrom_stays_in_open_strip {c : ClosedStrip} (hc : c ∈ stripInterior)
    (p : ClosedStrip) {s : I} (hs : (s : ℝ) < 1) :
    shrinkFrom c (s, p) ∈ stripInterior :=
  mixReal_strict_of_left hc p.2.2 hs

private theorem mixReal_sub_center (x y : ℝ) (s : I) :
    mixReal x y s - x = (s : ℝ) * (y - x) := by dsimp [mixReal]; ring

theorem shrinkFrom_eq_center_imp {c p : ClosedStrip} {s : I} (hs : 0 < (s : ℝ))
    (he : shrinkFrom c (s, p) = c) : p = c := by
  have h₁ : mixReal c.1 p.1 s = c.1 := congrArg (fun q : ClosedStrip => q.1) he
  have h₂ : mixReal (c.2 : ℝ) (p.2 : ℝ) s = (c.2 : ℝ) :=
    congrArg (fun q : ClosedStrip => (q.2 : ℝ)) he
  have hc₁ := (mixReal_sub_center c.1 p.1 s).symm.trans (sub_eq_zero.mpr h₁)
  have hc₂ := (mixReal_sub_center (c.2 : ℝ) (p.2 : ℝ) s).symm.trans (sub_eq_zero.mpr h₂)
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hc₁).resolve_left hs.ne'))
    (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hc₂).resolve_left hs.ne')))

theorem shrinkFrom_fundamental_dist_bound {a : ℝ} {c p : ClosedStrip}
    (hc : c ∈ fundamentalRectangle a) (hp : p ∈ fundamentalRectangle a) (s : I) :
    dist (shrinkFrom c (s, p)) c ≤ 2 * (s : ℝ) := by
  have hc' : c.1 ∈ Icc a (a + 1) := hc
  have hp' : p.1 ∈ Icc a (a + 1) := hp
  have ha : |p.1 - c.1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp'.1, hc'.2], by linarith [hp'.2, hc'.1]⟩
  have hr : |(p.2 : ℝ) - (c.2 : ℝ)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [p.2.2.1, c.2.2.2], by linarith [p.2.2.2, c.2.2.1]⟩
  change max |mixReal c.1 p.1 s - c.1|
      |mixReal (c.2 : ℝ) (p.2 : ℝ) s - (c.2 : ℝ)| ≤ 2 * (s : ℝ)
  rw [max_le_iff, mixReal_sub_center, mixReal_sub_center, abs_mul, abs_mul, abs_of_nonneg s.2.1]
  refine ⟨?_, ?_⟩
  · calc
      (s : ℝ) * |p.1 - c.1| ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left ha s.2.1
      _ ≤ 2 * (s : ℝ) := by linarith [s.2.1]
  · nlinarith [mul_le_mul_of_nonneg_left hr s.2.1]

private theorem mixReal_affine_in_second (c a b : ℝ) (s t : I) :
    mixReal c (mixReal a b t) s = mixReal (mixReal c a s) (mixReal c b s) t := by
  dsimp [mixReal]
  ring

private theorem mixRadius_affine_in_second (c u v : Radius) (s t : I) :
    mixRadius c (mixRadius u v t) s = mixRadius (mixRadius c u s) (mixRadius c v s) t :=
  Subtype.ext (mixReal_affine_in_second _ _ _ _ _)

private theorem angleEdge_map_shrink (c : ClosedStrip) (s : I) (a b : ℝ) (u : Radius) :
    (angleEdge a b u).map (continuous_shrinkFrom_fixed_scale c s) =
      angleEdge (mixReal c.1 a s) (mixReal c.1 b s) (mixRadius c.2 u s) := by
  apply Path.ext
  funext t
  exact Prod.ext (mixReal_affine_in_second _ _ _ _ _) rfl

private theorem radialEdge_map_shrink (c : ClosedStrip) (s : I) (x : ℝ) (u v : Radius) :
    (radialEdge x u v).map (continuous_shrinkFrom_fixed_scale c s) =
      radialEdge (mixReal c.1 x s) (mixRadius c.2 u s) (mixRadius c.2 v s) := by
  apply Path.ext
  funext t
  exact Prod.ext rfl (mixRadius_affine_in_second _ _ _ _ _)

/-- The same counterclockwise parameter, not just an arbitrary nearby loop:
a positive scale produces the literal affine sides of the smaller rectangle. -/
theorem rectangleTrace_map_shrink (c : ClosedStrip) (s : I) (a b : ℝ) (u v : Radius) :
    (rectangleTrace a b u v).map (continuous_shrinkFrom_fixed_scale c s) =
      rectangleTrace (mixReal c.1 a s) (mixReal c.1 b s) (mixRadius c.2 u s) (mixRadius c.2 v s) := by
  simp only [rectangleTrace, Path.map_trans, ← Path.map_symm,
    angleEdge_map_shrink, radialEdge_map_shrink]
  rfl

theorem fundamentalTrace_shrink_exact (c : ClosedStrip) (s : I) (a : ℝ) (t : I) :
    shrinkFrom c (s, fundamentalTrace a t) =
      rectangleTrace (mixReal c.1 a s) (mixReal c.1 (a + 1) s)
        (mixRadius c.2 bottomRadius s) (mixRadius c.2 topRadius s) t := by
  exact congrArg (fun p => p t) (rectangleTrace_map_shrink c s a (a + 1) bottomRadius topRadius)

theorem shrunk_extent_contains_center {x a b : ℝ} (hx : x ∈ Ioo a b) {s : I}
    (hs : 0 < (s : ℝ)) : x ∈ Ioo (mixReal x a s) (mixReal x b s) := by
  constructor
  · exact sub_neg.mp (by rw [mixReal_sub_center]; exact mul_neg_of_pos_of_neg hs (sub_neg.mpr hx.1))
  · have h := mul_pos hs (sub_pos.mpr hx.2)
    exact sub_pos.mp (by rwa [mixReal_sub_center])

#print axioms shrinkFrom_eq_center_imp
#print axioms shrinkFrom_fundamental_dist_bound
#print axioms fundamentalTrace_shrink_exact
#print axioms shrunk_extent_contains_center
end CannasHarness.Ch05NativeRectangleShrink

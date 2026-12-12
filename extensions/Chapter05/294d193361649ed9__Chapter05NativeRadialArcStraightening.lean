import CannasHarness.Chapter05NativeRadialSeparatingCoordinate

/-! Literal ambient straightening for the original two-leg radial
translation arc, not an arbitrary arc-straightening theorem. The
same chart transfers through any given plane homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeRadialArcStraightening
open Set Function Topology Metric unitInterval
open Ch05LiteralStripPlaneExtension Ch05SupportedAxisCutIsotopy
  Ch05NativeRadialSeparatingCoordinate Ch05SimplePathCutAndJoin

def nativeRadialArc (m a b : Plane) : Path a b :=
  (Path.segment m a).symm.trans (Path.segment m b)

theorem native_radial_left (m a b : Plane) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    nativeRadialArc m a b t = (1 - 2 * (t : ℝ)) • (a - m) + m := by
  let j : I := ⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
  rw [nativeRadialArc, Path.trans_apply, dif_pos ht, Path.symm_apply]
  change (Path.segment m a) (unitInterval.symm j) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module']
  rfl

theorem native_radial_right (m a b : Plane) (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    nativeRadialArc m a b t = (2 * (t : ℝ) - 1) • (b - m) + m := by
  rw [nativeRadialArc, Path.trans_apply, dif_neg ht, Path.segment_apply, AffineMap.lineMap_apply_module']

private def translateCenter (m : Plane) : Plane ≃ₜ Plane where
  toFun q := q - m
  invFun q := q + m
  left_inv q := sub_add_cancel q m
  right_inv q := add_sub_cancel_right q m
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

private def twoRayY (u v : Plane) (x : ℝ) : ℝ :=
  (u.2 / u.1) * min x 0 + (v.2 / v.1) * max x 0

private theorem continuous_twoRayY (u v : Plane) : Continuous (twoRayY u v) :=
  (continuous_const.mul (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.max continuous_const))

private def straightenShear (u v : Plane) : Plane ≃ₜ Plane where
  toFun p := (p.1, p.2 - twoRayY u v p.1)
  invFun p := (p.1, p.2 + twoRayY u v p.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub ((continuous_twoRayY u v).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add ((continuous_twoRayY u v).comp continuous_fst))

private theorem shear_smul_left (u v : Plane) (hu : u.1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    straightenShear u v (t • u) = horizontalAxis (t * u.1) := by
  apply Prod.ext
  · rfl
  · change t * u.2 - ((u.2 / u.1) * min (t * u.1) 0 + (v.2 / v.1) * max (t * u.1) 0) = 0
    have hw := mul_nonpos_of_nonneg_of_nonpos ht hu.le
    rw [min_eq_left hw, max_eq_right hw, mul_zero, add_zero]
    field_simp [hu.ne]; ring

private theorem shear_smul_right (u v : Plane) (hv : 0 < v.1) {t : ℝ} (ht : 0 ≤ t) :
    straightenShear u v (t • v) = horizontalAxis (t * v.1) := by
  apply Prod.ext
  · rfl
  · change t * v.2 - ((u.2 / u.1) * min (t * v.1) 0 + (v.2 / v.1) * max (t * v.1) 0) = 0
    have hw := mul_nonneg ht hv.le
    rw [min_eq_right hw, max_eq_left hw, mul_zero, zero_add]
    field_simp [hv.ne']; ring

/-- Exact ordered straightening of a path. A closed embedding alone is
not this datum; here the chart is an actual ambient homeomorphism. -/
structure OrderedAxisChart {a b : Plane} (P : Path a b) where
  coords : Plane ≃ₜ Plane
  on_axis : ∀ t : I, (coords (P t)).2 = 0
  strictly_increasing : StrictMono (fun t : I => (coords (P t)).1)

theorem ordered_chart_native_radial_arc {m a b : Plane} {R : ℝ}
    (hR : 0 < R) (ha : a ∈ sphere m R) (hb : b ∈ sphere m R) (hab : a ≠ b) :
    Nonempty (OrderedAxisChart (nativeRadialArc m a b)) := by
  let x := a - m
  let y := b - m
  have hxN : ‖x‖ = R := (dist_eq_norm a m).symm.trans (mem_sphere.mp ha)
  have hyN : ‖y‖ = R := (dist_eq_norm b m).symm.trans (mem_sphere.mp hb)
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hxN.symm ▸ hR.ne')
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (hyN.symm ▸ hR.ne')
  have hxy : x ≠ y := fun h => hab (sub_left_injective h)
  obtain ⟨T,hu,hv⟩ := distinct_equal_radius_vectors_have_linear_separation hx hy hxy (hxN.trans hyN.symm)
  let u := T x
  let v := T y
  let J : Plane ≃ₜ Plane := ((translateCenter m).trans T.toHomeomorph).trans (straightenShear u v)
  have hJleft (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
      J (nativeRadialArc m a b t) = horizontalAxis ((1 - 2 * (t : ℝ)) * u.1) := by
    rw [native_radial_left m a b t ht]
    change straightenShear u v (T (((1 - 2 * (t : ℝ)) • x + m) - m)) = _
    rw [add_sub_cancel_right, map_smul]
    exact shear_smul_left u v hu (by linarith)
  have hJright (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
      J (nativeRadialArc m a b t) = horizontalAxis ((2 * (t : ℝ) - 1) * v.1) := by
    rw [native_radial_right m a b t ht]
    change straightenShear u v (T (((2 * (t : ℝ) - 1) • y + m) - m)) = _
    rw [add_sub_cancel_right, map_smul]
    exact shear_smul_right u v hv (by linarith [lt_of_not_ge ht])
  refine ⟨J,?_ ,?_⟩
  · intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hJleft t ht]; rfl
    · rw [hJright t ht]; rfl
  · intro s t hst
    change (J (nativeRadialArc m a b s)).1 < (J (nativeRadialArc m a b t)).1
    have hs' : (s : ℝ) < t := hst
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [hJleft s hs]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [hJleft t ht]
        change (1 - 2 * (s : ℝ)) * u.1 < (1 - 2 * (t : ℝ)) * u.1
        exact mul_lt_mul_of_neg_right (by linarith) hu
      · rw [hJright t ht]
        change (1 - 2 * (s : ℝ)) * u.1 < (2 * (t : ℝ) - 1) * v.1
        have h₁ : (1 - 2 * (s : ℝ)) * u.1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.le
        have h₂ : 0 < (2 * (t : ℝ) - 1) * v.1 := mul_pos (by linarith [lt_of_not_ge ht]) hv
        exact h₁.trans_lt h₂
    · have ht : ¬ (t : ℝ) ≤ 1 / 2 := fun h => hs (hs'.le.trans h)
      rw [hJright s hs, hJright t ht]
      change (2 * (s : ℝ) - 1) * v.1 < (2 * (t : ℝ) - 1) * v.1
      exact mul_lt_mul_of_pos_right (by linarith) hv

theorem ordered_axis_chart_injective {a b : Plane} {P : Path a b} (A : OrderedAxisChart P) :
    Injective P := by
  intro s t h
  exact A.strictly_increasing.injective (congrArg (fun p => (A.coords p).1) h)

def ordered_axis_chart_conjugate_arc {a b : Plane} {P : Path a b}
    (A : OrderedAxisChart P) (B : Plane ≃ₜ Plane) :
    OrderedAxisChart (P.map B.continuous) where
  coords := B.symm.trans A.coords
  on_axis t := by
    change (A.coords (B.symm (B (P t)))).2 = 0
    rw [B.symm_apply_apply]
    exact A.on_axis t
  strictly_increasing := by
    intro s t hst
    change (A.coords (B.symm (B (P s)))).1 < (A.coords (B.symm (B (P t)))).1
    rw [B.symm_apply_apply,B.symm_apply_apply]
    exact A.strictly_increasing hst

theorem cutPath_range_eq_exact_Icc {a b : Plane} (P : Path a b) {s t : I} (hst : s ≤ t) :
    range (cutPath P s t) = P '' Icc s t := by
  apply subset_antisymm (cutPath_range_subset P hst)
  rintro w ⟨v,hv,rfl⟩
  let f := Set.Icc.convexComb s t
  have hc : Continuous f := Set.Icc.continuous_convexComb _ _
  have hV : v ∈ Icc (f 0) (f 1) := by simpa [f] using hv
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from unitInterval.le_one _)
    hc.continuousOn hV
  exact ⟨u,congrArg P hu⟩

theorem ordered_axis_chart_maps_exact_cut {a b : Plane} {P : Path a b} (A : OrderedAxisChart P)
    {s t : I} (hst : s ≤ t) :
    A.coords '' range (cutPath P s t) =
      horizontalArc (A.coords (P s)).1 (A.coords (P t)).1 := by
  rw [cutPath_range_eq_exact_Icc P hst, ← Set.image_comp]
  let f : I → ℝ := fun u => (A.coords (P u)).1
  have hf : Continuous f := continuous_fst.comp (A.coords.continuous.comp P.continuous)
  have hs (u : I) : A.coords (P u) = horizontalAxis (f u) := Prod.ext rfl (A.on_axis u)
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨f u,⟨A.strictly_increasing.monotone hu.1,A.strictly_increasing.monotone hu.2⟩,(hs u).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hst hf.continuousOn hv
    exact ⟨u,hu,(hs u).trans (congrArg horizontalAxis he)⟩

theorem ordered_axis_chart_maps_prefix {a b : Plane} {P : Path a b} (A : OrderedAxisChart P)
    (s : I) :
    A.coords '' (P '' Icc (0 : I) s) = horizontalArc (A.coords a).1 (A.coords (P s)).1 := by
  rw [← cutPath_range_eq_exact_Icc P (unitInterval.nonneg s),
    ordered_axis_chart_maps_exact_cut A (unitInterval.nonneg s),P.source]

theorem ordered_axis_chart_maps_full {a b : Plane} {P : Path a b} (A : OrderedAxisChart P) :
    A.coords '' range P = horizontalArc (A.coords a).1 (A.coords b).1 := by
  have hI : Icc (0 : I) 1 = univ := by
    rw [eq_univ_iff_forall]
    exact fun x => ⟨unitInterval.nonneg x,unitInterval.le_one x⟩
  have he := ordered_axis_chart_maps_prefix A (1 : I)
  rwa [hI,image_univ,P.target] at he

#print axioms ordered_chart_native_radial_arc
#print axioms ordered_axis_chart_conjugate_arc
#print axioms ordered_axis_chart_maps_exact_cut
#print axioms ordered_axis_chart_maps_full
end CannasHarness.Ch05NativeRadialArcStraightening

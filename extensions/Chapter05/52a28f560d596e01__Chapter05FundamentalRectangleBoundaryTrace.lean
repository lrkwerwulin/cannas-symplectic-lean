import CannasHarness.Chapter05AnnulusUniqueLiftZero

/-! Actual counterclockwise oriented traces of the four rectangle edges,
with literal real affine side parameters. The displacement on the
fundamental trace is exactly the previously accepted boundary loop. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05FundamentalRectangleBoundaryTrace
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop
  Ch05AnnulusUniqueLiftZero

def mixReal (x y : ℝ) (t : I) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mixReal_bounds {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (t : I) : mixReal x y t ∈ Icc a b := by
  have ht₀ : 0 ≤ (t : ℝ) := t.2.1
  have ht₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine ⟨?_, ?_⟩
  · calc
      a = (1 - (t : ℝ)) * a + (t : ℝ) * a := by ring
      _ ≤ mixReal x y t := add_le_add (mul_le_mul_of_nonneg_left hx.1 ht₁)
        (mul_le_mul_of_nonneg_left hy.1 ht₀)
  · calc
      mixReal x y t ≤ (1 - (t : ℝ)) * b + (t : ℝ) * b :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ht₁) (mul_le_mul_of_nonneg_left hy.2 ht₀)
      _ = b := by ring

theorem mixReal_continuous {X : Type*} [TopologicalSpace X]
    {x y : X → ℝ} {t : X → I} (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun p => mixReal (x p) (y p) (t p)) := by
  have htc := continuous_subtype_val.comp ht
  exact ((continuous_const.sub htc).mul hx).add (htc.mul hy)

@[simp] theorem mixReal_zero (x y : ℝ) : mixReal x y 0 = x := by simp [mixReal]
@[simp] theorem mixReal_one (x y : ℝ) : mixReal x y 1 = y := by simp [mixReal]
@[simp] theorem mixReal_same (x : ℝ) (t : I) : mixReal x x t = x := by dsimp [mixReal]; ring

def mixRadius (u v : Radius) (t : I) : Radius :=
  ⟨mixReal (u : ℝ) (v : ℝ) t, mixReal_bounds u.2 v.2 t⟩

@[simp] theorem mixRadius_zero (u v : Radius) : mixRadius u v 0 = u := by
  exact Subtype.ext (mixReal_zero _ _)

@[simp] theorem mixRadius_one (u v : Radius) : mixRadius u v 1 = v := by
  exact Subtype.ext (mixReal_one _ _)

theorem mixRadius_bottom_top (t : I) : mixRadius bottomRadius topRadius t = radiusAt t := by
  apply Subtype.ext
  change mixReal (-1) 1 t = 2 * (t : ℝ) - 1
  dsimp [mixReal]
  ring

def angleEdge (a b : ℝ) (r : Radius) : Path ((a, r) : ClosedStrip) (b, r) where
  toFun t := (mixReal a b t, r)
  continuous_toFun := (mixReal_continuous continuous_const continuous_const continuous_id).prodMk
    continuous_const
  source' := by simp
  target' := by simp

def radialEdge (x : ℝ) (u v : Radius) : Path ((x, u) : ClosedStrip) (x, v) where
  toFun t := (x, mixRadius u v t)
  continuous_toFun := continuous_const.prodMk <|
    (mixReal_continuous continuous_const continuous_const continuous_id).subtype_mk _
  source' := by simp
  target' := by simp

/-- Actual four-side traversal, beginning at the lower left corner. -/
def rectangleTrace (a b : ℝ) (u v : Radius) :
    Path ((a, u) : ClosedStrip) (a, u) :=
  (angleEdge a b u).trans ((radialEdge b u v).trans
    ((angleEdge a b v).symm.trans (radialEdge a u v).symm))

def fundamentalTrace (a : ℝ) : Path ((a, bottomRadius) : ClosedStrip) (a, bottomRadius) :=
  rectangleTrace a (a + 1) bottomRadius topRadius

def onFundamentalBoundary (a : ℝ) : Set ClosedStrip :=
  {p | p.1 ∈ Icc a (a + 1) ∧
    (p.1 = a ∨ p.1 = a + 1 ∨ p.2 = bottomRadius ∨ p.2 = topRadius)}

theorem fundamentalTrace_on_boundary (a : ℝ) (t : I) :
    fundamentalTrace a t ∈ onFundamentalBoundary a := by
  have ht : fundamentalTrace a t ∈ range (fundamentalTrace a) := mem_range_self t
  simp only [fundamentalTrace, rectangleTrace, Path.trans_range, Path.symm_range] at ht
  unfold fundamentalTrace rectangleTrace
  rcases ht with hb | hr | hu | hl
  · obtain ⟨w, hw⟩ := hb
    rw [← hw]
    exact ⟨mixReal_bounds ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ w, Or.inr (Or.inr (Or.inl rfl))⟩
  · obtain ⟨w, hw⟩ := hr
    rw [← hw]
    exact ⟨⟨(show a ≤ a + 1 by linarith), le_rfl⟩, Or.inr (Or.inl rfl)⟩
  · obtain ⟨w, hw⟩ := hu
    rw [← hw]
    exact ⟨mixReal_bounds ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ w, Or.inr (Or.inr (Or.inr rfl))⟩
  · obtain ⟨w, hw⟩ := hl
    rw [← hw]
    exact ⟨⟨le_rfl, (show a ≤ a + 1 by linarith)⟩, Or.inl rfl⟩

theorem fundamentalTrace_avoids_interior_center {a : ℝ} {p : ClosedStrip}
    (ha : p.1 ∈ Ioo a (a + 1)) (hr : p ∈ stripInterior) (t : I) :
    fundamentalTrace a t ≠ p := by
  intro h
  have hb := fundamentalTrace_on_boundary a t
  rw [h] at hb
  have hr' : (p.2 : ℝ) ∈ Ioo (-1) 1 := hr
  rcases hb.2 with hl | hright | hlow | htop
  · exact (ne_of_gt ha.1) hl
  · exact (ne_of_lt ha.2) hright
  · exact (ne_of_gt hr'.1) (congrArg Subtype.val hlow)
  · exact (ne_of_lt hr'.2) (congrArg Subtype.val htop)

private theorem displacement_trace_trans {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) {p q r : ClosedStrip} {x y z : PuncturedPlane}
    (γ : Path p q) (γ' : Path q r) (δ : Path x y) (δ' : Path y z)
    (h : ∀ t, (δ t : ℝ × ℝ) = displacement F (γ t))
    (h' : ∀ t, (δ' t : ℝ × ℝ) = displacement F (γ' t)) (t : I) :
    ((δ.trans δ') t : ℝ × ℝ) = displacement F ((γ.trans γ') t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

private theorem displacement_trace_symm {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) {p q : ClosedStrip} {x y : PuncturedPlane}
    (γ : Path p q) (δ : Path x y)
    (h : ∀ t, (δ t : ℝ × ℝ) = displacement F (γ t)) (t : I) :
    (δ.symm t : ℝ × ℝ) = displacement F (γ.symm t) := h (unitInterval.symm t)

private theorem angleEdge_unit_apply (a : ℝ) (r : Radius) (t : I) :
    angleEdge a (a + 1) r t = (a + (t : ℝ), r) := by
  apply Prod.ext
  · change mixReal a (a + 1) t = a + (t : ℝ)
    dsimp [mixReal]
    ring
  · rfl

private theorem radialEdge_fundamental_apply (a : ℝ) (t : I) :
    radialEdge a bottomRadius topRadius t = (a, radiusAt t) :=
  Prod.ext rfl (mixRadius_bottom_top t)

/-- At each exact traversal parameter the old punctured-plane loop is the
same actual lift displacement, not a replacement representative. -/
theorem fundamentalTrace_displacement_exact {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (a : ℝ)
    (hbot : ∀ x, displacement F (x, bottomRadius) ≠ 0)
    (htop : ∀ x, displacement F (x, topRadius) ≠ 0)
    (hseam : ∀ r : Radius, displacement F (a, r) ≠ 0) (t : I) :
    ((fundamentalBoundaryDisplacementLoop F a hbot htop hseam t : PuncturedPlane) : ℝ × ℝ) =
      displacement F (fundamentalTrace a t) := by
  have Hb (s : I) : ((horizontalDisplacementLoop F a bottomRadius hbot s : PuncturedPlane) : ℝ × ℝ) =
      displacement F (angleEdge a (a + 1) bottomRadius s) := by
    rw [angleEdge_unit_apply]
    rfl
  have Hr (s : I) : ((verticalDisplacementPath F a hseam 1 s : PuncturedPlane) : ℝ × ℝ) =
      displacement F (radialEdge (a + 1) bottomRadius topRadius s) := by
    rw [radialEdge_fundamental_apply]
    change displacement F (stripDeck 1 (a, radiusAt s)) = displacement F (a + 1, radiusAt s)
    simp
  have Ht (s : I) : ((horizontalDisplacementLoop F a topRadius htop s : PuncturedPlane) : ℝ × ℝ) =
      displacement F (angleEdge a (a + 1) topRadius s) := by
    rw [angleEdge_unit_apply]
    rfl
  have Hl (s : I) : ((verticalDisplacementPath F a hseam 0 s : PuncturedPlane) : ℝ × ℝ) =
      displacement F (radialEdge a bottomRadius topRadius s) := by
    rw [radialEdge_fundamental_apply]
    change displacement F (stripDeck 0 (a, radiusAt s)) = displacement F (a, radiusAt s)
    simp
  unfold fundamentalBoundaryDisplacementLoop fundamentalTrace rectangleTrace
  exact displacement_trace_trans F _ _ _ _ Hb (fun s =>
    displacement_trace_trans F _ _ _ _ Hr (fun w =>
      displacement_trace_trans F _ _ _ _ (displacement_trace_symm F _ _ Ht)
        (displacement_trace_symm F _ _ Hl) w) s) t

#print axioms fundamentalTrace_on_boundary
#print axioms fundamentalTrace_avoids_interior_center
#print axioms fundamentalTrace_displacement_exact
end CannasHarness.Ch05FundamentalRectangleBoundaryTrace

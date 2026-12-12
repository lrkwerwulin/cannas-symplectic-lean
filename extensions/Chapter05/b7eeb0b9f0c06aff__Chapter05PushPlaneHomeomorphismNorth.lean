import CannasHarness.Chapter05LiteralStripPlaneExtension

/-! An explicit planar homeomorphism isotopy for a map already equal to
the identity on the lower half-plane. At positive time translate the
whole modification north by 1/t - 1. At time zero it has left every
neighborhood of every finite point, so the joint map is continuous. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05PushPlaneHomeomorphismNorth
open Set Function Filter Topology unitInterval
open Ch05LiteralStripPlaneExtension

private def verticalTranslation (a : ℝ) : Plane ≃ₜ Plane :=
  (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight a)

private def raised (f : Plane ≃ₜ Plane) (a : ℝ) : Plane ≃ₜ Plane :=
  ((verticalTranslation (-a)).trans f).trans (verticalTranslation a)

private theorem raised_apply (f : Plane ≃ₜ Plane) (a : ℝ) (p : Plane) :
    raised f a p = ((f (p.1, p.2 + (-a))).1, (f (p.1, p.2 + (-a))).2 + a) := rfl

private def shiftSize (t : I) : ℝ := 1 / (t : ℝ) - 1

private def drag (f : Plane ≃ₜ Plane) (t : I) : Plane ≃ₜ Plane :=
  if t = 0 then Homeomorph.refl _ else raised f (shiftSize t)

private theorem raised_on_fixed_lower (f : Plane ≃ₜ Plane)
    (hf : ∀ p : Plane, p.2 ≤ (-1 : ℝ) → f p = p)
    {a : ℝ} {p : Plane} (hp : p.2 - a ≤ -1) :
    raised f a p = p := by
  rw [raised_apply, hf _ (by simpa only [sub_eq_add_neg] using hp)]
  apply Prod.ext
  · rfl
  · change p.2 + -a + a = p.2
    ring

private theorem drag_continuous (f : Plane ≃ₜ Plane)
    (hf : ∀ p : Plane, p.2 ≤ (-1 : ℝ) → f p = p) :
    Continuous (fun v : I × Plane => drag f v.1 v.2) := by
  rw [continuous_iff_continuousAt]
  intro v
  let c : I × Plane → ℝ := fun w => (w.1 : ℝ)
  let y : I × Plane → ℝ := fun w => w.2.2
  have hc : Continuous c := continuous_subtype_val.comp continuous_fst
  have hy : Continuous y := continuous_snd.comp continuous_snd
  by_cases hz : v.1 = 0
  · let B : ℝ := max 1 (v.2.2 + 4)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    have hts : ∀ᶠ w in 𝓝 v, c w < 1 / B := hc.continuousAt.eventually_lt continuousAt_const
      (show c v < 1 / B from by simpa [c, hz] using hB)
    have hys : ∀ᶠ w in 𝓝 v, y w < v.2.2 + 1 := hy.continuousAt.eventually_lt continuousAt_const
      (show y v < v.2.2 + 1 from by dsimp [y]; linarith)
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [hts, hys] with w wt wy
    by_cases hw : w.1 = 0
    · simp [drag, hw]
    · have hpos : 0 < c w :=
        lt_of_le_of_ne w.1.2.1 (fun h => hw (Subtype.ext h.symm))
      have hm : c w * B < 1 := (lt_div_iff₀ hB).mp wt
      have hr : B < 1 / c w := (lt_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hm)
      rw [drag, if_neg hw]
      apply raised_on_fixed_lower f hf
      have hbound : v.2.2 + 4 ≤ B := le_max_right _ _
      change w.2.2 - (1 / c w - 1) ≤ -1
      change w.2.2 < v.2.2 + 1 at wy
      linarith
  · have hcz : c v ≠ 0 := fun h => hz (Subtype.ext h)
    have hA : ContinuousAt (fun w : I × Plane => shiftSize w.1) v :=
      (continuousAt_const.div hc.continuousAt hcz).sub continuousAt_const
    have harg : ContinuousAt (fun w : I × Plane => (w.2.1, w.2.2 + (-shiftSize w.1))) v :=
      (continuous_fst.comp continuous_snd).continuousAt.prodMk (hy.continuousAt.add hA.neg)
    have hg := f.continuous.continuousAt.comp harg
    have hout : ContinuousAt
        (fun w : I × Plane => ((f (w.2.1, w.2.2 + (-shiftSize w.1))).1,
          (f (w.2.1, w.2.2 + (-shiftSize w.1))).2 + shiftSize w.1)) v :=
      (continuous_fst.continuousAt.comp hg).prodMk
        ((continuous_snd.continuousAt.comp hg).add hA)
    apply hout.congr_of_eventuallyEq
    filter_upwards [(continuous_fst : Continuous (Prod.fst : I × Plane → I)).continuousAt.eventually_ne hz]
      with w hw
    rw [drag, if_neg hw, raised_apply]

/-- Every actual plane homeomorphism identical on the lower half-plane
admits a jointly continuous path of true homeomorphisms from identity. -/
theorem lower_halfPlane_identity_has_isotopy (f : Plane ≃ₜ Plane)
    (hf : ∀ p : Plane, p.2 ≤ (-1 : ℝ) → f p = p) :
    ∃ H : I → Plane ≃ₜ Plane, (Continuous (fun v : I × Plane => H v.1 v.2)) ∧
      (∀ p, H 0 p = p) ∧ (∀ p, H 1 p = f p) := by
  refine ⟨drag f, drag_continuous f hf, ?_, ?_⟩
  · intro p
    simp [drag]
  · intro p
    have h : (1 : I) ≠ 0 := fun he =>
      (one_ne_zero (α := ℝ)) (congrArg (fun t : I => (t : ℝ)) he)
    rw [drag, if_neg h, raised_apply]
    have hs : shiftSize 1 = 0 := by change (1 : ℝ) / 1 - 1 = 0; norm_num
    rw [hs, neg_zero, add_zero, add_zero]

#print axioms lower_halfPlane_identity_has_isotopy
end CannasHarness.Ch05PushPlaneHomeomorphismNorth

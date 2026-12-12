import Mathlib.Topology.Homotopy.Path

/-! Actual based path homotopies used for the Poincare--Birkhoff displacement
loop. These are homotopies in the punctured plane and not a supplied index. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05PuncturedPlanePathCancellation

abbrev PuncturedPlane := {p : ℝ × ℝ // p ≠ 0}

private def contractParam {p : Path (0 : I) 0} (z : I × I) : I :=
  ⟨(1 - (z.1 : ℝ)) * (p z.2 : ℝ),
    mul_nonneg (sub_nonneg.mpr z.1.property.2) (p z.2).property.1,
    (mul_le_mul_of_nonneg_right (show 1 - (z.1 : ℝ) ≤ 1 by linarith [z.1.property.1])
      (p z.2).property.1).trans
      (by simpa using (p z.2).property.2)⟩

private theorem unitInterval_loop_contracts (p : Path (0 : I) 0) :
    p.Homotopic (Path.refl 0) := by
  let H : ContinuousMap.Homotopy p.toContinuousMap (Path.refl (0 : I)).toContinuousMap := {
    toFun := contractParam (p := p)
    continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (p.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := by
      intro t
      apply Subtype.ext
      simp [contractParam]
    map_one_left := by
      intro t
      apply Subtype.ext
      simp [contractParam]
  }
  refine ⟨{ toHomotopy := H, prop' := ?_ }⟩
  intro t x hx
  change x = 0 ∨ x = 1 at hx
  rcases hx with rfl | rfl
  · apply Subtype.ext
    simp [H, contractParam]
  · apply Subtype.ext
    simp [H, contractParam]

private def unitInterval_path : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

/-- A pause, a path, a pause, and its reverse is nullhomotopic. This proof
actually contracts the traversal parameter in the closed unit interval,
then maps it through the given path; no groupoid law is assumed. -/
theorem based_backtrack_with_pauses {X : Type*} [TopologicalSpace X] {a b : X}
    (v : Path a b) :
    ((Path.refl a).trans (v.trans ((Path.refl b).trans v.symm))).Homotopic (Path.refl a) := by
  let u : Path (0 : I) 1 := unitInterval_path
  let p : Path (0 : I) 0 := (Path.refl 0).trans (u.trans ((Path.refl 1).trans u.symm))
  let V : C(I, X) := v.toContinuousMap
  have h := ((unitInterval_loop_contracts p).map V).pathCast v.source.symm v.source.symm
  have h₁ : (p.map V.continuous).cast v.source.symm v.source.symm =
      (Path.refl a).trans (v.trans ((Path.refl b).trans v.symm)) := by
    ext t
    simp only [p, Path.map_trans, ← Path.map_symm, Path.cast_coe]
    simp [u, unitInterval_path, V, Path.trans_apply, Path.symm_apply]
  have h₂ : ((Path.refl (0 : I)).map V.continuous).cast v.source.symm v.source.symm =
      Path.refl a := by
    ext t
    exact v.source
  rwa [h₁, h₂] at h

private def mix (a b : ℝ × ℝ) (t : I) : ℝ × ℝ :=
  ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1, (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2)

private theorem mix_sign {s : ℝ} {a b : ℝ × ℝ} (t : I)
    (ha : 0 < s * a.1) (hb : 0 < s * b.1) : 0 < s * (mix a b t).1 := by
  have ht := t.property
  have heq : s * (mix a b t).1 =
      (1 - (t : ℝ)) * (s * a.1) + (t : ℝ) * (s * b.1) := by dsimp [mix]; ring
  rw [heq]
  rcases lt_or_eq_of_le ht.2 with ht' | ht'
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') ha) (mul_nonneg ht.1 hb.le)
  · simpa [ht'] using hb

/-- A loop whose actual vectors stay in one strict horizontal half-plane
contracts to its own base vector in that half-plane and the punctured plane. -/
theorem signed_halfplane_loop_contracts {a : PuncturedPlane}
    (p : Path a a) (s : ℝ) (hs : ∀ t : I, 0 < s * (p t).1.1) :
    p.Homotopic (Path.refl a) := by
  have ha : 0 < s * a.1.1 := by simpa using hs 0
  let H : I × I → ℝ × ℝ := fun z => mix (p z.2).1 a.1 z.1
  have hH : Continuous H := by
    have ht : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hp : Continuous fun z : I × I => (p z.2).1 := continuous_subtype_val.comp
      (p.continuous.comp continuous_snd)
    exact (((continuous_const.sub ht).mul hp.fst).add (ht.mul continuous_const)).prodMk
      (((continuous_const.sub ht).mul hp.snd).add (ht.mul continuous_const))
  have hnon : ∀ z, H z ≠ 0 := by
    intro z h
    have hh := mix_sign z.1 (hs z.2) ha
    change 0 < s * (H z).1 at hh
    rw [h] at hh
    simp at hh
  let HH : ContinuousMap.Homotopy p.toContinuousMap (Path.refl a).toContinuousMap := {
    toFun z := ⟨H z, hnon z⟩
    continuous_toFun := hH.subtype_mk _
    map_zero_left := by
      intro t
      apply Subtype.ext
      apply Prod.ext <;> simp [H, mix]
    map_one_left := by
      intro t
      apply Subtype.ext
      apply Prod.ext <;> simp [H, mix]
  }
  refine ⟨{ toHomotopy := HH, prop' := ?_ }⟩
  intro t x hx
  change x = 0 ∨ x = 1 at hx
  rcases hx with rfl | rfl
  · apply Subtype.ext
    apply Prod.ext <;> simp [HH, H, mix] <;> ring
  · apply Subtype.ext
    apply Prod.ext <;> simp [HH, H, mix] <;> ring

#print axioms based_backtrack_with_pauses
#print axioms signed_halfplane_loop_contracts
end CannasHarness.Ch05PuncturedPlanePathCancellation

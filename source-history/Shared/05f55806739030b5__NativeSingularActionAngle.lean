import CannasHarness.NativeMomentNormalSymplectic

noncomputable section
open Set
open scoped ContDiff Classical BigOperators

namespace CannasHarness.NativeDelzant

abbrev VisibleCoordinate {n : ℕ} (z : Fin n → ℂ) := { i : Fin n // z i ≠ 0 }

abbrev VisibleCount {n : ℕ} (z : Fin n → ℂ) :=
  Fintype.card (VisibleCoordinate z)

def visibleEnumeration {n : ℕ} (z : Fin n → ℂ) :
    Fin (VisibleCount z) ≃ VisibleCoordinate z :=
  (Fintype.equivFin _).symm

def faceReadout {n : ℕ} (z : Fin n → ℂ) (v : Fin n → ℂ) :
    (Fin (VisibleCount z) → ℂ) × (ZeroCoordinate z → ℂ) :=
  (fun i => v (visibleEnumeration z i).val, fun i => v i.val)

def faceAssemble {n : ℕ} (z : Fin n → ℂ)
    (v : (Fin (VisibleCount z) → ℂ) × (ZeroCoordinate z → ℂ)) (i : Fin n) : ℂ :=
  if h : z i = 0 then v.2 ⟨i,h⟩ else v.1 ((visibleEnumeration z).symm ⟨i,h⟩)

theorem faceReadout_contDiff {n : ℕ} (z : Fin n → ℂ) :
    ContDiff ℝ ∞ (faceReadout z) := by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun i => contDiff_apply ℝ ℂ (visibleEnumeration z i).val
  · exact contDiff_pi.mpr fun i => contDiff_apply ℝ ℂ i.val

theorem faceAssemble_contDiff {n : ℕ} (z : Fin n → ℂ) :
    ContDiff ℝ ∞ (faceAssemble z) := by
  apply contDiff_pi.mpr
  intro i
  unfold faceAssemble
  split
  · exact (contDiff_apply ℝ ℂ _).comp contDiff_snd
  · exact (contDiff_apply ℝ ℂ _).comp contDiff_fst

def faceCoordinateHomeomorph {n : ℕ} (z : Fin n → ℂ) :
    (Fin n → ℂ) ≃ₜ (Fin (VisibleCount z) → ℂ) × (ZeroCoordinate z → ℂ) where
  toFun := faceReadout z
  invFun := faceAssemble z
  left_inv v := by
    funext i
    by_cases hi : z i = 0
    · simp [faceAssemble, faceReadout, hi]
    · simp [faceAssemble, faceReadout, hi]
  right_inv v := by
    apply Prod.ext
    · funext i
      have hi := (visibleEnumeration z i).property
      change faceAssemble z v (visibleEnumeration z i).val = v.1 i
      simp [faceAssemble, hi]
    · funext i
      change faceAssemble z v i.val = v.2 i
      simp [faceAssemble, i.property]
  continuous_toFun := (faceReadout_contDiff z).continuous
  continuous_invFun := (faceAssemble_contDiff z).continuous

/-- Polar action-angle coordinates only on the nonzero factors; the
vanishing coordinates remain genuinely complex in the local chart. -/
def singularActionAngleChart {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    OpenPartialHomeomorph (RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ))
      (Fin n → ℂ) :=
  ((geometricActionAnglePatch c).prod (OpenPartialHomeomorph.refl _)).transHomeomorph
    (faceCoordinateHomeomorph z).symm

theorem singularActionAngleChart_target {n : ℕ} (z v : Fin n → ℂ)
    (c : Fin (VisibleCount z) → ℝ) :
    v ∈ (singularActionAngleChart z c).target ↔
      (faceReadout z v).1 ∈ actualAngleTarget c :=
  show (faceReadout z v).1 ∈ actualAngleTarget c ∧ (faceReadout z v).2 ∈ univ ↔ _ by simp

theorem singularActionAngleChart_covers_basepoint {n : ℕ} (z : Fin n → ℂ) :
    ∃ c, z ∈ (singularActionAngleChart z c).target := by
  obtain ⟨c,hc⟩ := exists_actualAngleTarget_of_free (faceReadout z z).1
    (fun i => (visibleEnumeration z i).property)
  exact ⟨c, (singularActionAngleChart_target z z c).2 hc⟩

theorem singularActionAngleChart_smooth {n : ℕ} (z : Fin n → ℂ)
    (c : Fin (VisibleCount z) → ℝ) :
    ContDiffOn ℝ ∞ (singularActionAngleChart z c :
      RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ) → (Fin n → ℂ))
      (singularActionAngleChart z c).source ∧
    ContDiffOn ℝ ∞ ((singularActionAngleChart z c).symm :
      (Fin n → ℂ) → RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ))
      (singularActionAngleChart z c).target := by
  refine ⟨?_,?_⟩
  · change ContDiffOn ℝ ∞ (fun p : RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ) =>
      faceAssemble z (actionAngleLift p.1, p.2)) (positiveAnglePatch c ×ˢ univ)
    refine (faceAssemble_contDiff z).comp_contDiffOn ?_
    exact (((geometricActionAnglePatch_smooth c).1.comp contDiff_fst.contDiffOn
      (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn)
  · change ContDiffOn ℝ ∞ (fun v : Fin n → ℂ =>
      (actualAngleCoords c (faceReadout z v).1, (faceReadout z v).2)) _
    refine ((actualAngleCoords_contDiffOn c).comp
      (contDiff_fst.comp (faceReadout_contDiff z)).contDiffOn ?_).prodMk
      (contDiff_snd.comp (faceReadout_contDiff z)).contDiffOn
    exact fun _ hv => (singularActionAngleChart_target z _ c).1 hv

/-- The true inverse chart reads out the moment variables on the nonzero
factors; the remaining components of the actual moment map are the
quadratic functions of the retained complex coordinates. -/
theorem singularActionAngleChart_moment {n : ℕ} (z v : Fin n → ℂ)
    (c : Fin (VisibleCount z) → ℝ) (hv : v ∈ (singularActionAngleChart z c).target) :
    (∀ j, standardMoment v (visibleEnumeration z j).val =
      ((singularActionAngleChart z c).symm v).1.1 j) ∧
    (∀ i : ZeroCoordinate z, standardMoment v i.val =
      Real.pi * Complex.normSq (((singularActionAngleChart z c).symm v).2 i)) := by
  have htarget := (singularActionAngleChart_target z v c).1 hv
  obtain ⟨w, _, hw⟩ := htarget
  have hfree (j : Fin (VisibleCount z)) : (faceReadout z v).1 j ≠ 0 :=
    hw ▸ w.property j
  refine ⟨?_, fun _ => rfl⟩
  intro j
  change standardMoment (faceReadout z v).1 j = (actualAngleCoords c (faceReadout z v).1).1 j
  rw [actualAngleCoords_fst_eq_moment c _ hfree]

def faceReadoutLinear {n : ℕ} (z : Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℝ] (Fin (VisibleCount z) → ℂ) × (ZeroCoordinate z → ℂ) where
  toFun := faceReadout z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faceReadout_omega {n : ℕ} (z v u : Fin n → ℂ) :
    standardOmega (faceReadout z v).1 (faceReadout z u).1 +
      normalCoordinateOmega (faceReadout z v).2 (faceReadout z u).2 = standardOmega v u := by
  let f (i : Fin n) := coordinateOmega (v i) (u i)
  have he : (∑ i : Fin (VisibleCount z), f (visibleEnumeration z i).val) =
      ∑ i : VisibleCoordinate z, f i.val :=
    Equiv.sum_comp (visibleEnumeration z) (fun i => f i.val)
  change (∑ i : Fin (VisibleCount z), f (visibleEnumeration z i).val) +
      (∑ i : ZeroCoordinate z, f i.val) = ∑ i, f i
  rw [he, add_comm]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => z i = 0) f

/-- On the whole target of the local chart, its actual inverse derivative
carries the standard form to the sum of the visible canonical angle form
and the original complex symplectic form in the vanishing factors. -/
theorem singularActionAngleChart_inverse_pairing {n : ℕ} (z v : Fin n → ℂ)
    (c : Fin (VisibleCount z) → ℝ) (hv : v ∈ (singularActionAngleChart z c).target)
    (u w : Fin n → ℂ) :
    let p := fderiv ℝ ((singularActionAngleChart z c).symm :
      (Fin n → ℂ) → RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ)) v u
    let q := fderiv ℝ ((singularActionAngleChart z c).symm :
      (Fin n → ℂ) → RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ)) v w
    (∑ j, (p.1.1 j * q.1.2 j - p.1.2 j * q.1.1 j)) +
      normalCoordinateOmega p.2 q.2 = standardOmega u w := by
  have ht := (singularActionAngleChart_target z v c).1 hv
  have hc := ((actualAngleCoords_contDiffOn c) _ ht).contDiffAt
    ((actualAngleTarget_isOpen c).mem_nhds ht)
  have hA : DifferentiableAt ℝ (actualAngleCoords c) (faceReadout z v).1 :=
    hc.differentiableAt (by simp)
  let L := (faceReadoutLinear z).toContinuousLinearMap
  have hF : HasFDerivAt (fun y : Fin n → ℂ => (faceReadout z y).1)
      ((ContinuousLinearMap.fst ℝ _ _).comp L) v :=
    ((ContinuousLinearMap.fst ℝ _ _).comp L).hasFDerivAt
  have hS : HasFDerivAt (fun y : Fin n → ℂ => (faceReadout z y).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp L) v :=
    ((ContinuousLinearMap.snd ℝ _ _).comp L).hasFDerivAt
  have hD := (hA.hasFDerivAt.comp v hF).prodMk hS
  have eq (a : Fin n → ℂ) :
      fderiv ℝ ((singularActionAngleChart z c).symm :
        (Fin n → ℂ) → RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ)) v a =
      (fderiv ℝ (actualAngleCoords c) (faceReadout z v).1 (faceReadout z a).1, (faceReadout z a).2) :=
    congrArg (fun D => D a) hD.fderiv
  dsimp only
  rw [eq u, eq w]
  exact congrArg (fun a => a + normalCoordinateOmega (faceReadout z u).2 (faceReadout z w).2)
    (geometricActionAnglePatch_inverse_pairing c _ ht _ _) |>.trans (faceReadout_omega z u w)

end CannasHarness.NativeDelzant

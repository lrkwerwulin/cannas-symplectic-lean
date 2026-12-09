import CannasHarness.NativeActionAngleGeometricPatch

noncomputable section
open Set Topology Filter
open scoped ContDiff

namespace CannasHarness.NativeDelzant

theorem exists_actualAngleTarget_of_free {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, z i ≠ 0) : ∃ c, z ∈ actualAngleTarget c := by
  let w : StandardFreeChart n := ⟨z, hz⟩
  obtain ⟨c, hc⟩ := angleWindow_targets_cover (standardFreePhase w)
  exact ⟨c, w, hc, rfl⟩

theorem actualAngleCoords_fst_eq_moment {n : ℕ} (c : Fin n → ℝ)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (actualAngleCoords c z).1 = standardMoment z := by
  rw [actualAngleCoords, dif_pos hz]
  rfl

theorem fderiv_standardMoment_eq_chart_fst {n : ℕ} (c : Fin n → ℝ)
    (z : Fin n → ℂ) (hz : z ∈ actualAngleTarget c) (v : Fin n → ℂ) :
    fderiv ℝ standardMoment z v = (fderiv ℝ (actualAngleCoords c) z v).1 := by
  have he : standardMoment =ᶠ[𝓝 z] (fun w => (actualAngleCoords c w).1) := by
    filter_upwards [(actualAngleTarget_isOpen c).mem_nhds hz] with w hw
    obtain ⟨u, _, rfl⟩ := hw
    exact (actualAngleCoords_fst_eq_moment c u.val u.property).symm
  have hd := (actualAngleCoords_contDiffAt c hz).differentiableAt (by simp)
  have h := hasFDerivAt_fst.comp z hd.hasFDerivAt
  exact congrArg (fun l : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) => l v)
    (h.congr_of_eventuallyEq he).fderiv

/-- Every point in the true free locus is regular for the actual moment map. -/
theorem fderiv_standardMoment_surjective_of_free {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    Function.Surjective (fderiv ℝ standardMoment z) := by
  obtain ⟨c, hc⟩ := exists_actualAngleTarget_of_free z hz
  let x := actualAngleCoords c z
  obtain ⟨hx, he⟩ := actualAngleCoords_right_data c z hc
  intro b
  refine ⟨fderiv ℝ actionAngleLift x (b, 0), ?_⟩
  rw [fderiv_standardMoment_eq_chart_fst c z hc, ← he,
    actualAngleCoords_fderiv c x hx, inverseActionAngleFDeriv_left hx.1]

/-- The vertical tangent kernel at every free point is its own symplectic
annihilator: the standard regular fibers are infinitesimally Lagrangian. -/
theorem standardMoment_vertical_eq_annihilator {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, z i ≠ 0) (v : Fin n → ℂ) :
    fderiv ℝ standardMoment z v = 0 ↔
      ∀ u : Fin n → ℂ, fderiv ℝ standardMoment z u = 0 → standardOmega v u = 0 := by
  obtain ⟨c, hc⟩ := exists_actualAngleTarget_of_free z hz
  let x := actualAngleCoords c z
  obtain ⟨hx, he⟩ := actualAngleCoords_right_data c z hc
  let L := fderiv ℝ (actualAngleCoords c) z
  have hfst (u : Fin n → ℂ) : fderiv ℝ standardMoment z u = (L u).1 :=
    fderiv_standardMoment_eq_chart_fst c z hc u
  have hl (u : Fin n → ℝ) : L (fderiv ℝ actionAngleLift x (0, u)) = (0, u) := by
    dsimp only [L]
    rw [← he, actualAngleCoords_fderiv c x hx, inverseActionAngleFDeriv_left hx.1]
  have hp (u : Fin n → ℂ) :
      (∑ i, ((L v).1 i * (L u).2 i - (L v).2 i * (L u).1 i)) = standardOmega v u :=
    geometricActionAnglePatch_inverse_pairing c z hc v u
  constructor
  · intro hv u hu
    rw [hfst] at hv hu
    rw [← hp u, hv, hu]
    simp
  · intro h
    rw [hfst]
    funext i
    let a : Fin n → ℝ := fun j => if j = i then 1 else 0
    let u := fderiv ℝ actionAngleLift x (0, a)
    have hu : L u = (0, a) := hl a
    have hs := h u ((hfst u).trans (congrArg Prod.fst hu))
    rw [← hp u, hu] at hs
    simpa [a] using hs

end CannasHarness.NativeDelzant

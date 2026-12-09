import CannasHarness.NativeActionAngleChartSmooth

noncomputable section
open Set Topology Filter
open scoped ContDiff

namespace CannasHarness.NativeDelzant

theorem actionAngleLift_mem_actualAngleTarget {n : ℕ} (c : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveAnglePatch c) :
    actionAngleLift x ∈ actualAngleTarget c := by
  let b : StandardPositiveMoments n := ⟨fun i => ⟨x.1 i, (hx.1 i).le⟩, fun i => hx.1 i⟩
  let w := (standardFreeProduct n).symm (b, angleWindow c x.2)
  refine ⟨w, ?_, (actionAngleLift_eq_periodicUnchart x hx.1 c).symm⟩
  change (standardFreeProduct n w).2 ∈ (angleWindow c).target
  rw [(standardFreeProduct n).apply_symm_apply (b, angleWindow c x.2)]
  exact (angleWindow c).map_source hx.2

theorem actualAngleCoords_left_inv {n : ℕ} (c : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveAnglePatch c) :
    actualAngleCoords c (actionAngleLift x) = x := by
  obtain ⟨hz, he⟩ := liftActualFreeProduct_on_patch c x hx
  exact (dif_pos hz).trans he

theorem actualAngleCoords_right_data {n : ℕ} (c : Fin n → ℝ)
    (z : Fin n → ℂ) (hz : z ∈ actualAngleTarget c) :
    actualAngleCoords c z ∈ positiveAnglePatch c ∧
      actionAngleLift (actualAngleCoords c z) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  simpa only [actualAngleCoords, dif_pos w.property] using actualAngleCoords_lift c w hw

/-- One partial homeomorphism on the entire geometric branch, not merely a
germ chosen at a point by the inverse function theorem. -/
def geometricActionAnglePatch {n : ℕ} (c : Fin n → ℝ) :
    OpenPartialHomeomorph (RealAngleLift n) (Fin n → ℂ) where
  toFun := actionAngleLift
  invFun := actualAngleCoords c
  source := positiveAnglePatch c
  target := actualAngleTarget c
  map_source' x hx := actionAngleLift_mem_actualAngleTarget c x hx
  map_target' z hz := (actualAngleCoords_right_data c z hz).1
  left_inv' x hx := actualAngleCoords_left_inv c x hx
  right_inv' z hz := (actualAngleCoords_right_data c z hz).2
  open_source := positiveAnglePatch_isOpen c
  open_target := actualAngleTarget_isOpen c
  continuousOn_toFun x hx :=
    (actionAngleLift_contDiffAt (show x ∈ positiveAnglePatch c from hx).1).continuousAt.continuousWithinAt
  continuousOn_invFun := (actualAngleCoords_contDiffOn c).continuousOn

theorem geometricActionAnglePatch_smooth {n : ℕ} (c : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (geometricActionAnglePatch c : RealAngleLift n → Fin n → ℂ)
      (geometricActionAnglePatch c).source ∧
    ContDiffOn ℝ ∞ ((geometricActionAnglePatch c).symm : (Fin n → ℂ) → RealAngleLift n)
      (geometricActionAnglePatch c).target :=
  ⟨fun _ hx => (actionAngleLift_contDiffAt (show _ ∈ positiveAnglePatch c from hx).1).contDiffWithinAt,
    actualAngleCoords_contDiffOn c⟩

/-- The differential of the genuine inverse coordinates has the canonical
symplectic pairing at every point of the open target. -/
theorem geometricActionAnglePatch_inverse_pairing {n : ℕ} (c : Fin n → ℝ)
    (z : Fin n → ℂ) (hz : z ∈ actualAngleTarget c) (v u : Fin n → ℂ) :
    let w := fderiv ℝ (actualAngleCoords c) z v
    let t := fderiv ℝ (actualAngleCoords c) z u
    (∑ i, (w.1 i * t.2 i - w.2 i * t.1 i)) = standardOmega v u := by
  obtain ⟨hx, he⟩ := actualAngleCoords_right_data c z hz
  let x := actualAngleCoords c z
  change (∑ i, ((fderiv ℝ (actualAngleCoords c) z v).1 i *
    (fderiv ℝ (actualAngleCoords c) z u).2 i -
    (fderiv ℝ (actualAngleCoords c) z v).2 i *
    (fderiv ℝ (actualAngleCoords c) z u).1 i)) = standardOmega v u
  have h (a : Fin n → ℂ) : fderiv ℝ (actualAngleCoords c) z a = inverseActionAngleFDeriv x a :=
    calc
      _ = fderiv ℝ (actualAngleCoords c) (actionAngleLift x) a := congrArg (fun p =>
        fderiv ℝ (actualAngleCoords c) p a) he.symm
      _ = _ := actualAngleCoords_fderiv c x hx a
  rw [h v, h u, ← standardOmega_fderiv_actionAngle hx.1,
    inverseActionAngleFDeriv_right hx.1 v, inverseActionAngleFDeriv_right hx.1 u]

end CannasHarness.NativeDelzant

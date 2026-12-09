import CannasHarness.NativeActionAngleBranchInverse

noncomputable section
open Set Topology Filter
open scoped ContDiff

namespace CannasHarness.NativeDelzant

/-- The geometric domain of the fixed real-angle branch. -/
def actualAngleTarget {n : ℕ} (c : Fin n → ℝ) : Set (Fin n → ℂ) :=
  Subtype.val '' (standardFreePhase ⁻¹' (angleWindow c).target :
    Set (StandardFreeChart n))

theorem actualAngleTarget_isOpen {n : ℕ} (c : Fin n → ℝ) :
    IsOpen (actualAngleTarget c) := by
  have ho : IsOpen {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by
    rw [show {z : Fin n → ℂ | ∀ i, z i ≠ 0} =
      ⋂ i : Fin n, (fun z : Fin n → ℂ => z i) ⁻¹' ({0} : Set ℂ)ᶜ by ext z; simp]
    exact isOpen_iInter_of_finite fun i =>
      isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
  exact ho.isOpenMap_subtype_val _
    ((angleWindow c).open_target.preimage (standardFreePhase_continuous n))

/-- The actual inverse coordinate function, extended arbitrarily by zero
off the nonzero-coordinate locus. -/
def actualAngleCoords {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℂ) : RealAngleLift n :=
  if h : ∀ i, z i ≠ 0 then liftActualFreeProduct c ⟨z, h⟩ else 0

theorem actualAngleCoords_lift {n : ℕ} (c : Fin n → ℝ) (z : StandardFreeChart n)
    (hz : standardFreePhase z ∈ (angleWindow c).target) :
    liftActualFreeProduct c z ∈ positiveAnglePatch c ∧
    actionAngleLift (liftActualFreeProduct c z) = z.val := by
  let p := standardFreeProduct n z
  let x := liftActualFreeProduct c z
  have hx : x ∈ positiveLift n := fun i => p.1.property i
  have ha : x.2 ∈ (angleWindow c).source := (angleWindow c).map_target hz
  refine ⟨⟨hx, ha⟩, ?_⟩
  rw [actionAngleLift_eq_periodicUnchart x hx c]
  have hb : (⟨fun i => ⟨x.1 i, (hx i).le⟩, fun i => hx i⟩ :
      StandardPositiveMoments n) = p.1 := by
    apply Subtype.ext
    funext i
    apply NNReal.eq
    rfl
  rw [hb, show angleWindow c x.2 = p.2 from (angleWindow c).right_inv hz]
  exact congrArg Subtype.val ((standardFreeProduct n).symm_apply_apply z)

theorem actualAngleCoords_eventually_inverse {n : ℕ} (c : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveAnglePatch c) :
    actualAngleCoords c =ᶠ[𝓝 (actionAngleLift x)] (actionAngleOpenPartialHomeomorph hx.1).symm := by
  filter_upwards [actionAngleLocalInverse_eventually_actual c x hx] with v hv
  obtain ⟨hv, hh⟩ := hv
  exact (dif_pos hv).trans hh

theorem actualAngleCoords_contDiffAt {n : ℕ} (c : Fin n → ℝ)
    {z : Fin n → ℂ} (hz : z ∈ actualAngleTarget c) :
    ContDiffAt ℝ ∞ (actualAngleCoords c) z := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨hx, he⟩ := actualAngleCoords_lift c w hw
  rw [← he]
  exact (actionAngleLocalInverse_contDiffAt hx.1).congr_of_eventuallyEq
    (actualAngleCoords_eventually_inverse c _ hx)

theorem actualAngleCoords_fderiv {n : ℕ} (c : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveAnglePatch c) (v : Fin n → ℂ) :
    fderiv ℝ (actualAngleCoords c) (actionAngleLift x) v =
      inverseActionAngleFDeriv x v := by
  have hd := (actionAngleLocalInverse_hasStrictFDerivAt hx.1).hasFDerivAt
  rw [(hd.congr_of_eventuallyEq (actualAngleCoords_eventually_inverse c x hx)).fderiv]
  exact actionAngleDifferentialEquiv_symm_apply hx.1 v

theorem actualAngleCoords_contDiffOn {n : ℕ} (c : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (actualAngleCoords c) (actualAngleTarget c) :=
  fun _ hz => (actualAngleCoords_contDiffAt c hz).contDiffWithinAt

end CannasHarness.NativeDelzant

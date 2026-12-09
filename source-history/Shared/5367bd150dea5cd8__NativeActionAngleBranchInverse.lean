import CannasHarness.NativeActionAnglePeriodic

noncomputable section
open Set Topology Filter
open scoped ContDiff

namespace CannasHarness.NativeDelzant

/-- Source of an actual positive-moment and real-angle patch. -/
def positiveAnglePatch {n : ℕ} (c : Fin n → ℝ) : Set (RealAngleLift n) :=
  positiveLift n ∩ Prod.snd ⁻¹' (angleWindow c).source

theorem positiveAnglePatch_isOpen {n : ℕ} (c : Fin n → ℝ) :
    IsOpen (positiveAnglePatch c) :=
  (positiveLift_isOpen n).inter ((angleWindow c).open_source.preimage continuous_snd)

def liftActualFreeProduct {n : ℕ} (c : Fin n → ℝ) (z : StandardFreeChart n) : RealAngleLift n :=
  let p := standardFreeProduct n z
  (fun i => (p.1.val i : ℝ), (angleWindow c).symm p.2)

/-- On the chosen branch the actual free-product charts recover the input
moment and the original lifted real angle, including the exact normalization. -/
theorem liftActualFreeProduct_on_patch {n : ℕ} (c : Fin n → ℝ) (x : RealAngleLift n)
    (hx : x ∈ positiveAnglePatch c) :
    ∃ hz : ∀ i, actionAngleLift x i ≠ 0,
      liftActualFreeProduct c ⟨actionAngleLift x, hz⟩ = x := by
  let b : StandardPositiveMoments n := ⟨fun i => ⟨x.1 i, (hx.1 i).le⟩, fun i => hx.1 i⟩
  let z := (standardFreeProduct n).symm (b, angleWindow c x.2)
  have he : actionAngleLift x = z.val := actionAngleLift_eq_periodicUnchart x hx.1 c
  refine ⟨he.symm ▸ z.property, ?_⟩
  have he' : (⟨actionAngleLift x, he.symm ▸ z.property⟩ : StandardFreeChart n) = z := Subtype.ext he
  rw [he']
  unfold liftActualFreeProduct
  rw [show standardFreeProduct n z = (b, angleWindow c x.2) from
    (standardFreeProduct n).apply_symm_apply _]
  exact Prod.ext rfl ((angleWindow c).left_inv hx.2)

/-- The smooth inverse supplied by IFT is the actual lifted free-product
coordinate map on a neighborhood of the chosen geometric point. -/
theorem actionAngleLocalInverse_eventually_actual {n : ℕ} (c : Fin n → ℝ)
    (x : RealAngleLift n) (hx : x ∈ positiveAnglePatch c) :
    ∀ᶠ z : Fin n → ℂ in 𝓝 (actionAngleLift x),
      ∃ hz : ∀ i, z i ≠ 0,
        liftActualFreeProduct c ⟨z, hz⟩ = (actionAngleOpenPartialHomeomorph hx.1).symm z := by
  let e := actionAngleOpenPartialHomeomorph hx.1
  have hxs : x ∈ e.source := actionAngleOpenPartialHomeomorph_source hx.1
  have hxt : actionAngleLift x ∈ e.target := actionAngleOpenPartialHomeomorph_target hx.1
  have hleft : e.symm (actionAngleLift x) = x := e.left_inv hxs
  have hc : ContinuousAt e.symm (actionAngleLift x) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxt)
  have hpatch : ∀ᶠ z in 𝓝 (actionAngleLift x), e.symm z ∈ positiveAnglePatch c :=
    hc.preimage_mem_nhds ((positiveAnglePatch_isOpen c).mem_nhds (hleft.symm ▸ hx))
  filter_upwards [hpatch, e.open_target.mem_nhds hxt] with z hz ht
  obtain ⟨hfree, h⟩ := liftActualFreeProduct_on_patch c (e.symm z) hz
  have heq : actionAngleLift (e.symm z) = z := e.right_inv ht
  refine ⟨heq ▸ hfree, ?_⟩
  exact (congrArg (liftActualFreeProduct c)
    (show (⟨z, heq ▸ hfree⟩ : StandardFreeChart n) = ⟨actionAngleLift (e.symm z), hfree⟩
      from Subtype.ext heq.symm)).trans h

end CannasHarness.NativeDelzant

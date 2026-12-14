import CannasHarness.Chapter23ActualCircleAdaptedQuotientEta
import CannasHarness.Chapter23ActualCircleFourNativeTangent

/-! Reindex and restrict the *same* originally constructed ambient
chart and its literal zero fiber. No new carriers or unrelated charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Function Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch23CircleSameCoordinateCharts
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleFourCoordinateReduction

private def pack4 (x : V 4) : Params := (x 0,(x 1,![x 2,x 3]))
private def unpack4 (z : Params) : V 4 := ![z.1,z.2.1,z.2.2 0,z.2.2 1]
private def pack3 (x : V 3) : ℝ × Eta := (x 0,![x 1,x 2])
private def unpack3 (z : ℝ × Eta) : V 3 := ![z.1,z.2 0,z.2 1]

private def line4 : V 4 ≃ₗ[ℝ] Params where
  toFun := pack4
  invFun := unpack4
  left_inv x := funext (by intro j; fin_cases j <;> rfl)
  right_inv := by
    intro z
    exact Prod.ext rfl (Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl)))
  map_add' := by
    intro x y
    exact Prod.ext rfl (Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl)))
  map_smul' := by
    intro r x
    exact Prod.ext rfl (Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl)))

private def line3 : V 3 ≃ₗ[ℝ] (ℝ × Eta) where
  toFun := pack3
  invFun := unpack3
  left_inv x := funext (by intro j; fin_cases j <;> rfl)
  right_inv := by
    intro z
    exact Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl))
  map_add' := by
    intro x y
    exact Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl))
  map_smul' := by
    intro r x
    exact Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl))

def ambientReindex : V 4 ≃L[ℝ] Params := line4.toContinuousLinearEquiv
def levelReindex : V 3 ≃L[ℝ] (ℝ × Eta) := line3.toContinuousLinearEquiv

/-- The actual middle coordinate zero embedding in right-nested
parameter space, changing no other coordinate. -/
def zeroEmbed (z : ℝ × Eta) : Params := (z.1,(0,z.2))

private theorem zeroEmbed_continuous : Continuous zeroEmbed :=
  continuous_fst.prodMk (continuous_const.prodMk continuous_snd)

theorem reindex_zero_inclusion (z : V 3) :
    ambientReindex (includeZero z) = zeroEmbed (levelReindex z) := by
  exact Prod.ext rfl (Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl)))

theorem reindex_zero_projection (z : V 3) :
    (levelReindex z).2 = projectEta z := by
  funext j
  fin_cases j <;> rfl

theorem reindex_moment (z : V 4) :
    (ambientReindex z).2.1 = z 1 := rfl

theorem reindex_central_time (t : ℝ) :
    ambientReindex (Ch23CircleFourNativeTangent.thetaLine 0 t) = (t,(0,0)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (Ch23CircleFourNativeTangent.thetaLine 0 t) 0 = t
    simp [Ch23CircleFourNativeTangent.thetaLine, axis]
  · change (Ch23CircleFourNativeTangent.thetaLine 0 t) 1 = 0
    simp [Ch23CircleFourNativeTangent.thetaLine, axis]
  · funext j
    fin_cases j
    · change (Ch23CircleFourNativeTangent.thetaLine 0 t) 2 = 0
      simp [Ch23CircleFourNativeTangent.thetaLine, axis]
    · change (Ch23CircleFourNativeTangent.thetaLine 0 t) 3 = 0
      simp [Ch23CircleFourNativeTangent.thetaLine, axis]

variable (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb)
  (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)

/-- The same original ambient inverse chart, with coordinates
reindexed but its underlying ambient map left unchanged. -/
def ambientInverseRaw : OpenPartialHomeomorph (V 4) Amb :=
  ambientReindex.toHomeomorph.transOpenPartialHomeomorph h.c.symm

theorem ambient_raw_apply (z : V 4) :
    ambientInverseRaw μ flow s u p h z = h.c.symm (ambientReindex z) := rfl

theorem ambient_raw_symm_apply (x : Amb) :
    (ambientInverseRaw μ flow s u p h).symm x = ambientReindex.symm (h.c x) := rfl

theorem ambient_raw_zero_mem : 0 ∈ (ambientInverseRaw μ flow s u p h).source := by
  have h0 : 0 ∈ h.c.target := h.center ▸ h.c.map_source h.mem_center
  change ambientReindex 0 ∈ h.c.target
  simpa only [map_zero] using h0

theorem ambient_raw_zero : ambientInverseRaw μ flow s u p h 0 = p := by
  rw [ambient_raw_apply,map_zero,← h.center,h.c.left_inv h.mem_center]

private theorem level_preimage_zero {z : ℝ × Eta} (hz : zeroEmbed z ∈ h.c.target) :
    μ (h.c.symm (zeroEmbed z)) = 0 := by
  have hv := h.c.map_target hz
  exact (h.moment_here _ hv).symm.trans (congrArg (fun y : Params ↦ y.2.1) (h.c.right_inv hz))

private def zeroChartInverse (z : V 3) : ZeroFiber μ := by
  classical
  exact if hz : zeroEmbed (levelReindex z) ∈ h.c.target then
    ⟨h.c.symm (zeroEmbed (levelReindex z)), level_preimage_zero μ flow s u p h hz⟩
  else ⟨p,hp⟩

private theorem zeroChartInverse_val {z : V 3} (hz : zeroEmbed (levelReindex z) ∈ h.c.target) :
    (zeroChartInverse μ flow s u p hp h z).val = h.c.symm (zeroEmbed (levelReindex z)) := by
  classical
  simp only [zeroChartInverse, dif_pos hz]

private theorem zeroCoords_embed_of_source {x : ZeroFiber μ} (hx : x.val ∈ h.c.source) :
    zeroEmbed (paramsAtZero μ flow s u p h x) = h.c x.val :=
  Prod.ext rfl (Prod.ext ((h.moment_here x.val hx).trans x.property).symm rfl)

/-- The actual native topological open three-coordinate chart on the
literal zero fiber of the same constructed ambient coordinates. -/
noncomputable def zeroChart : OpenPartialHomeomorph (ZeroFiber μ) (V 3) where
  toFun x := levelReindex.symm (paramsAtZero μ flow s u p h x)
  invFun := zeroChartInverse μ flow s u p hp h
  source := (Subtype.val : ZeroFiber μ → Amb) ⁻¹' h.c.source
  target := (zeroEmbed ∘ levelReindex) ⁻¹' h.c.target
  map_source' x hx := by
    change zeroEmbed (levelReindex (levelReindex.symm (paramsAtZero μ flow s u p h x))) ∈ h.c.target
    rw [ContinuousLinearEquiv.apply_symm_apply,zeroCoords_embed_of_source μ flow s u p h hx]
    exact h.c.map_source hx
  map_target' z hz := by
    change (zeroChartInverse μ flow s u p hp h z).val ∈ h.c.source
    rw [zeroChartInverse_val μ flow s u p hp h hz]
    exact h.c.map_target hz
  left_inv' x hx := by
    have ht : zeroEmbed (levelReindex (levelReindex.symm (paramsAtZero μ flow s u p h x))) ∈
        h.c.target := by
      rw [ContinuousLinearEquiv.apply_symm_apply,zeroCoords_embed_of_source μ flow s u p h hx]
      exact h.c.map_source hx
    apply Subtype.ext
    rw [zeroChartInverse_val μ flow s u p hp h ht,ContinuousLinearEquiv.apply_symm_apply,
      zeroCoords_embed_of_source μ flow s u p h hx,h.c.left_inv hx]
  right_inv' z hz := by
    let x := zeroChartInverse μ flow s u p hp h z
    change levelReindex.symm (paramsAtZero μ flow s u p h x) = z
    have hx : h.c x.val = zeroEmbed (levelReindex z) := by
      rw [zeroChartInverse_val μ flow s u p hp h hz]
      exact h.c.right_inv (show zeroEmbed (levelReindex z) ∈ h.c.target from hz)
    have he : paramsAtZero μ flow s u p h x = levelReindex z := by
      change ((h.c x.val).1,(h.c x.val).2.2) = levelReindex z
      rw [hx]
      rfl
    rw [he, ContinuousLinearEquiv.symm_apply_apply]
  open_source := h.c.open_source.preimage continuous_subtype_val
  open_target := h.c.open_target.preimage (zeroEmbed_continuous.comp levelReindex.continuous)
  continuousOn_toFun := by
    have hc : ContinuousOn (h.c ∘ (Subtype.val : ZeroFiber μ → Amb))
        ((Subtype.val : ZeroFiber μ → Amb) ⁻¹' h.c.source) :=
      h.c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx)
    exact levelReindex.symm.continuous.comp_continuousOn (hc.fst.prodMk hc.snd.snd)
  continuousOn_invFun := by
    have hc : ContinuousOn (h.c.symm ∘ (zeroEmbed ∘ levelReindex))
        ((zeroEmbed ∘ levelReindex) ⁻¹' h.c.target) :=
      h.c.symm.continuousOn.comp (zeroEmbed_continuous.comp levelReindex.continuous).continuousOn
        (fun _ hx ↦ hx)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hc.congr (fun _ hz ↦ zeroChartInverse_val μ flow s u p hp h hz))

theorem zeroChart_center_mem : (⟨p,hp⟩ : ZeroFiber μ) ∈ (zeroChart μ flow s u p hp h).source :=
  h.mem_center

theorem zeroChart_center : zeroChart μ flow s u p hp h ⟨p,hp⟩ = 0 := by
  change levelReindex.symm ((h.c p).1,(h.c p).2.2) = 0
  rw [h.center]
  exact map_zero levelReindex.symm

theorem zeroChart_inclusion {x : ZeroFiber μ} (hx : x ∈ (zeroChart μ flow s u p hp h).source) :
    ambientInverseRaw μ flow s u p h (includeZero (zeroChart μ flow s u p hp h x)) = x.val := by
  rw [ambient_raw_apply,reindex_zero_inclusion]
  change h.c.symm (zeroEmbed (levelReindex (levelReindex.symm (paramsAtZero μ flow s u p h x)))) = x.val
  rw [ContinuousLinearEquiv.apply_symm_apply,zeroCoords_embed_of_source μ flow s u p h hx,h.c.left_inv hx]

theorem zeroChart_transverse (x : ZeroFiber μ) :
    projectEta (zeroChart μ flow s u p hp h x) = (h.c x.val).2.2 := by
  rw [← reindex_zero_projection]
  change (levelReindex (levelReindex.symm (paramsAtZero μ flow s u p h x))).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

#print axioms zeroChart
#print axioms zeroChart_inclusion
#print axioms zeroChart_transverse
end CannasHarness.Ch23CircleSameCoordinateCharts

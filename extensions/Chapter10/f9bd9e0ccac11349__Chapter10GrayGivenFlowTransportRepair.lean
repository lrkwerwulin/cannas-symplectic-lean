import CannasHarness.Chapter10GrayMoserFieldsRepair
import CannasHarness.Chapter10GrayFlowCoordinateRepair
import CannasHarness.Chapter10GrayScalarTransportRepair

/-! NEW narrow rechecked transport adapter. Historical source is
unchanged; every formerly missing linear/path primitive used here is
provided by the separately checked new reconstruction modules. -/

/-!
# The actual conformal transport on any smooth integrating isotopy

For the exact original contact family and our intrinsic Gray field,
a genuinely integrating smooth isotopy satisfies the original
kernel pushforward on all of [0,1], including the endpoints, with
the actual positive integral factor. The conditional reduction
isolates only the compact-global smooth flow existence problem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch10GrayGivenFlowTransportRepair

open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
open Ch10GrayRankOneSolver Ch10GrayClosedStripRepair Ch10GrayMoserFieldsRepair
open Ch10GrayCoordinateVariationRepair Ch10GrayFlowCoordinateRepair
open Ch10GrayScalarTransportRepair Ch18CompactPathIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I₀" => Ioo (0 : ℝ) 1

/-- The actual evaluated pullback at a fixed initial tangent vector. -/
def observed (α : ℝ → Form E M 1) (ρ : Isotopy E M) (x : M) (v : E) (t : ℝ) : ℝ :=
  Form.eval₁ (α t) (ρ.atTime t x) (mfderiv IE IE (ρ.atTime t) x v)

private theorem observed_eq_chart_germ (α : ℝ → Form E M 1) (ρ : Isotopy E M) (x : M)
    (v : E) (t : ℝ) :
    let y := chartAt E x x
    let p := ρ.atTime t x
    let f := flowCoordinate ρ x p
    (observed α ρ x v) =ᶠ[𝓝 t] fun s ↦
      familyChartCovector α p (s,f (s,y)) (dx f (s,y) (chartDerivative x x v)) := by
  let p := ρ.atTime t x
  let c := chartAt E p
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, ρ.atTime s x ∈ c.source :=
    (isotopy_time_contMDiff ρ x).continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source E p))
  filter_upwards [hnear] with s hs
  exact (flowCoordinate_eval₁ ρ (α s) x p (mem_chart_source E x) hs v).symm

/-- Smoothness on the original closed strip is sufficient for
continuity of the actual evaluated pullback at the endpoints. -/
theorem observed_continuousOn (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (ρ : Isotopy E M) (x : M) (v : E) :
    ContinuousOn (observed α ρ x v) I := by
  intro t ht
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let w := chartDerivative x x v
  let a := familyChartCovector α p
  have hx : x ∈ e.source := mem_chart_source E x
  have hy : y ∈ e.target := e.map_source hx
  have hp : p ∈ c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x (t,y) = p := congrArg (fun u : M ↦ ρ.atTime t u) (e.left_inv hx)
  have hC : f (t,y) ∈ c.target := c.map_source (hPoint.symm ▸ hp)
  have hF := flowCoordinate_contDiffAt ρ x p (z := (t,y)) hy (hPoint.symm ▸ hp)
  have hJ : ContinuousAt (fun s : ℝ ↦ (s,y)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hF' : ContinuousAt (fun s : ℝ ↦ f (s,y)) t :=
    hF.continuousAt.tendsto.comp hJ.tendsto
  have hP : ContinuousAt (fun s : ℝ ↦ (s,f (s,y))) t :=
    continuous_id.continuousAt.prodMk hF'
  have hT : Tendsto (fun s : ℝ ↦ (s,f (s,y))) (𝓝[I] t)
      (𝓝[I ×ˢ c.target] (t,f (t,y))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hP.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    have hU : ∀ᶠ s : ℝ in 𝓝 t, f (s,y) ∈ c.target :=
      hF'.preimage_mem_nhds (c.open_target.mem_nhds hC)
    filter_upwards [self_mem_nhdsWithin, hU.filter_mono nhdsWithin_le_nhds] with s hs hu
    exact ⟨hs,hu⟩
  have hA : ContinuousWithinAt (fun s : ℝ ↦ a (s,f (s,y))) I t :=
    ((familyChartCovector_contDiffOn α hα p) (t,f (t,y)) ⟨ht,hC⟩).continuousWithinAt.tendsto.comp hT
  have hX : ContinuousAt (fun z : ℝ × E ↦ dx f z w) (t,y) :=
    (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt.clm_apply continuousAt_const
  have hη : ContinuousAt (fun s : ℝ ↦ dx f (s,y) w) t := hX.tendsto.comp hJ.tendsto
  have hObs := hA.clm_apply hη.continuousWithinAt
  exact hObs.congr_of_eventuallyEq_of_mem
    ((observed_eq_chart_germ α ρ x v t).filter_mono nhdsWithin_le_nhds) ht

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem scalar_along_continuousOn (κ : ℝ → M → ℝ)
    (hκ : NativeScalarSmoothOnTime (E := E) κ) (ρ : Isotopy E M) (x : M) :
    ContinuousOn (fun s : ℝ ↦ κ s (ρ.atTime s x)) I := by
  intro t ht
  let p := ρ.atTime t x
  let e := chartAt E p
  let g : ℝ → M := fun s ↦ ρ.atTime s x
  let z : ℝ → ℝ × E := fun s ↦ (s,e (g s))
  let ψ : ℝ × E → ℝ := fun q ↦ κ q.1 (e.symm q.2)
  have hp : p ∈ e.source := mem_chart_source E p
  have hG : ContinuousAt g t := (isotopy_time_contMDiff ρ x).continuous.continuousAt
  have heAt : ContinuousAt (e : M → E) (g t) :=
    (e.continuousOn p hp).continuousAt (e.open_source.mem_nhds hp)
  have hC : ContinuousAt (fun s : ℝ ↦ e (g s)) t := heAt.tendsto.comp hG.tendsto
  have hZ : ContinuousAt z t := continuous_id.continuousAt.prodMk hC
  have hN : ∀ᶠ s : ℝ in 𝓝 t, g s ∈ e.source :=
    hG.preimage_mem_nhds (e.open_source.mem_nhds hp)
  have hT : Tendsto z (𝓝[I] t) (𝓝[I ×ˢ e.target] (z t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hZ.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,hN.filter_mono nhdsWithin_le_nhds] with s hs h
    exact ⟨hs,e.map_source h⟩
  have hψ : ContinuousWithinAt ψ (I ×ˢ e.target) (z t) :=
    ((hκ p) (z t) ⟨ht,e.map_source hp⟩).continuousWithinAt
  have hZψ : ContinuousWithinAt (fun s : ℝ ↦ ψ (z s)) I t := hψ.tendsto.comp hT
  apply hZψ.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with s hs
  change κ s (g s) = κ s (e.symm (e (g s)))
  rw [e.left_inv hs]

/-- Use the actual manifold velocity to show the actual conformal ODE.
This is a local chart proof about a given integrating isotopy, not
an added assumption on its spatial differential. -/
theorem observed_hasDerivAt (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (hsmooth : ∀ t ∈ I, (α t).IsSmooth)
    (ρ : Isotopy E M) (R X : ℝ → (x : M) → TangentSpace IE x)
    (hxS : NativeFieldSmoothOnTime X)
    (hPair : ∀ t ∈ I, ∀ x : M, NativeSolvesPair α t x (R t x) (X t x))
    (hFlow : SolvesIsotopyOn ρ X I₀) (x : M) (v : E)
    {t : ℝ} (ht : t ∈ I₀) :
    HasDerivAt (observed α ρ x v)
      (nativeTimeCovector α t (ρ.atTime t x) (R t (ρ.atTime t x)) * observed α ρ x v t) t := by
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let a := familyChartCovector α p
  let w := chartDerivative x x v
  let q : ℝ × E := (t,y)
  let V : ℝ × E → E := fun b ↦ chartDerivative (E := E) p (c.symm b.2) (show E from X b.1 (c.symm b.2))
  let Re : ℝ × E → E := fun b ↦ chartDerivative (E := E) p (c.symm b.2) (show E from R b.1 (c.symm b.2))
  let δ := stripTime c.target a
  let extSpatial :=  stripExterior c.target a
  have hx : x ∈ e.source := mem_chart_source E x
  have hy : y ∈ e.target := e.map_source hx
  have hp : p ∈ c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x q = p := congrArg (fun u : M ↦ ρ.atTime t u) (e.left_inv hx)
  have hMap : f q = c p := congrArg (fun u : M ↦ c u) hPoint
  have hr : f q ∈ c.target := hMap.symm ▸ c.map_source hp
  have hac : c.symm (f q) = p := by rw [hMap,c.left_inv hp]
  have hP0 := flowPoint_contMDiffAt ρ x (z := q) hy
  have hF := flowCoordinate_contDiffAt ρ x p (z := q) hy (hPoint.symm ▸ hp)
  have hY : ∀ᶠ z : ℝ × E in 𝓝 q, z.2 ∈ e.target :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy)
  have hT : ∀ᶠ z : ℝ × E in 𝓝 q, z.1 ∈ I₀ :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have hC : ∀ᶠ z : ℝ × E in 𝓝 q, flowPoint ρ x z ∈ c.source :=
    hP0.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hPoint.symm ▸ hp))
  have hODE : (dt f) =ᶠ[𝓝 q] fun z ↦ V (z.1,f z) := by
    filter_upwards [hY,hT,hC] with z hz hzt hzc
    rcases z with ⟨s,u⟩
    let r := flowPoint ρ x (s,u)
    rw [flowCoordinate_dt ρ x p hz hzc]
    change chartDerivative (E := E) p r (show E from mfderiv IR IE (fun s' : ℝ ↦ flowPoint ρ x (s',u)) s (1 : ℝ)) =
      chartDerivative (E := E) p (c.symm (c r)) (show E from X s (c.symm (c r)))
    rw [c.left_inv hzc]
    exact congrArg (fun z : E ↦ chartDerivative p r z) (hFlow s hzt (e.symm u))
  have hi : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  have hN : I ×ˢ c.target ∈ 𝓝 (t,f q) := by
    have hN' : I₀ ×ˢ c.target ∈ 𝓝 (t,f q) :=
      (isOpen_Ioo.prod c.open_target).mem_nhds ⟨ht,hr⟩
    exact Filter.mem_of_superset hN' (fun _ h ↦ ⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩)
  have ha := ((familyChartCovector_contDiffOn α hα p).contDiffAt hN).differentiableAt (by simp)
  have hv := ((hxS p).contDiffAt hN).differentiableAt (by simp)
  have eqAt {u : E} (hu : u ∈ c.target) :
      Ch10GrayMoserFieldsRepair.SolvesPair (a (t,u)) (δ (t,u)) (extSpatial (t,u)) (Re (t,u)) (V (t,u)) := by
    let m := c.symm u
    have hm : m ∈ c.source := c.map_target hu
    have he : c m = u := c.right_inv hu
    have hInv (z : E) : chartInverseDerivative p u (chartDerivative p m z) = z := by
      have h := chartDerivative_left_inv p hm z
      change chartInverseDerivative p (c m) (chartDerivative p m z) = z at h
      simpa only [he] using h
    apply (coordinate_native_pair_iff α hα p hi (hsmooth t hi) hu _ _).mpr
    change NativeSolvesPair α t m (chartInverseDerivative p u (chartDerivative (E := E) p m (show E from R t m)))
      (chartInverseDerivative p u (chartDerivative (E := E) p m (show E from X t m)))
    rw [hInv,hInv]
    exact hPair t hi m
  have hHoriz : ∀ᶠ u : E in 𝓝 (f q), a (t,u) (V (t,u)) = 0 :=
    (show ∀ᶠ u : E in 𝓝 (f q), u ∈ c.target from c.open_target.mem_nhds hr).mono
      (fun u hu ↦ (eqAt hu).2.2.1)
  have hδ : δ (t,f q) (Re (t,f q)) = nativeTimeCovector α t p (R t p) := by
    dsimp only [δ,Re]
    rw [familyChartTime_eq_native α hα p hi hr]
    change nativeTimeCovector α t (c.symm (f q))
      (chartInverseDerivative p (f q) (chartDerivative (E := E) p (c.symm (f q)) (show E from R t (c.symm (f q))))) = _
    rw [hac,hMap,chartDerivative_left_inv p hp]
  have hE (z : E) :
      spatialExterior a (t,f q) (V (t,f q)) z + timeDerivative a (t,f q) z =
        nativeTimeCovector α t p (R t p) * a (t,f q) z := by
    have hb := (eqAt hr).2.2.2 z
    rw [hδ] at hb
    unfold extSpatial δ stripExterior stripSpatial stripTime at hb
    rw [fderivWithin_of_mem_nhds hN] at hb
    exact hb
  have hObs := observed_eq_chart_germ α ρ x v t
  have hLocal := coordinate_contact_pullback_hasDerivAt a V f (q := q) hF ha hv
    hODE hHoriz (nativeTimeCovector α t p (R t p)) hE w
  exact (hLocal.congr_of_eventuallyEq hObs).congr_deriv
    (congrArg (fun z : ℝ ↦ nativeTimeCovector α t p (R t p) * z) hObs.self_of_nhds.symm)

/-- Given one actual integrating isotopy, the same original contact
form pulls back by precisely the positive exponential factor, globally
at each point and all closed times. -/
theorem genuine_gray_conformal_transport (α : ℝ → Form E M 1) (hα : Form.IsSmoothFamily α I)
    (hsmooth : ∀ t ∈ I, (α t).IsSmooth)
    (ρ : Isotopy E M) (R X : ℝ → (x : M) → TangentSpace IE x)
    (hxS : NativeFieldSmoothOnTime X)
    (hPair : ∀ t ∈ I, ∀ x : M, NativeSolvesPair α t x (R t x) (X t x))
    (hFlow : SolvesIsotopyOn ρ X I₀)
    (hκ : NativeScalarSmoothOnTime (E := E) (fun t x ↦ nativeTimeCovector α t x (R t x)))
    (x : M) (v : E) (t : UnitTime) :
    observed α ρ x v t.1 =
      Real.exp (∫ s in (0 : ℝ)..t.1,
        nativeTimeCovector α s (ρ.atTime s x) (R s (ρ.atTime s x))) * Form.eval₁ (α 0) x v := by
  let k : ℝ → ℝ := fun s ↦ nativeTimeCovector α s (ρ.atTime s x) (R s (ρ.atTime s x))
  have hk : ContinuousOn k I :=
    scalar_along_continuousOn (fun s x ↦ nativeTimeCovector α s x (R s x)) hκ ρ x
  have he : observed α ρ x v 0 = Form.eval₁ (α 0) x v := by
    have h0 : (fun x ↦ ρ.atTime 0 x) = (id : M → M) := funext ρ.starts
    unfold observed
    change Form.eval₁ (α 0) ((fun x ↦ ρ.atTime 0 x) x)
      (mfderiv IE IE (fun x ↦ ρ.atTime 0 x) x v) = _
    rw [h0,mfderiv_id]
    rfl
  have h := scalar_ODE_closed_from_interior k (observed α ρ x v) hk
    (observed_continuousOn α hα ρ x v)
    (fun t ht ↦ observed_hasDerivAt α hα hsmooth ρ R X hxS hPair hFlow x v ht) t
  rwa [he] at h

/-- The exact frozen Gray conclusion reduces to the construction
of one genuine smooth integrating isotopy for the actual closed-strip
time field. No extra assumption on derivatives of that isotopy. -/
theorem grayStability_of_closedStripFlow [FiniteDimensional ℝ E] [CompactSpace M]
    (hIntegration : ∀ X : ℝ → (x : M) → TangentSpace IE x,
      NativeFieldSmoothOnTime X → ∃ ρ : Isotopy E M, SolvesIsotopyOn ρ X I₀)
    (α : ℝ → Form E M 1) :
    grayStabilityStatement α := by
  intro hα hc
  obtain ⟨R,X,κ,_,hX,hκ,hPair,hκEq⟩ := gray_moser_fields α hα hc
  obtain ⟨ρ,hρ⟩ := hIntegration X hX
  refine ⟨ρ,?_⟩
  intro t ht x v
  have h := genuine_gray_conformal_transport α hα (fun s hs ↦ (hc s hs).1)
    ρ R X hX hPair hρ (by rwa [← hκEq]) x (show E from v) ⟨t,ht⟩
  change observed α ρ x v t =
    Real.exp (∫ s in (0 : ℝ)..t, nativeTimeCovector α s (ρ.atTime s x) (R s (ρ.atTime s x))) *
      Form.eval₁ (α 0) x v at h
  change Form.eval₁ (α 0) x v = 0 ↔ observed α ρ x v t = 0
  rw [h,mul_eq_zero,or_iff_right (Real.exp_pos _).ne']

end CannasHarness.Smooth.Ch10GrayGivenFlowTransportRepair

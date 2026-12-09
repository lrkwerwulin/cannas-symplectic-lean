import CannasHarness.NativeBochnerAverageChart

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace CannasHarness.NativeDelzant

variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [MeasurableMul G] in
/-- The actual corrected average in local coordinates has strict derivative Id
when the supplied coordinate action has the indicated tangent representation. -/
theorem compactChartAverage_hasStrictFDerivAt
    (μ : Measure G) [IsProbabilityMeasure μ] (ρ : G →* (E →L[ℝ] E))
    (hρ : Continuous ρ) (f : G → E → E) (Df : G × E → E →L[ℝ] E)
    (p : E) {U : Set E} (hU : IsOpen U) (hp : p ∈ U)
    (hD : ContinuousOn Df ((univ : Set G) ×ˢ U))
    (hder : ∀ (g : G) (x : E), x ∈ U → HasFDerivAt (f g) (Df (g,x)) x)
    (hc : ∀ x ∈ U, Continuous (fun g => f g x))
    (htan : ∀ g : G, Df (g,p) = ρ g) :
    HasStrictFDerivAt (compactChartAverage μ ρ f) (ContinuousLinearMap.id ℝ E) p := by
  let q (g : G) (x : E) := ρ g⁻¹ (f g x)
  let Dq (a : G × E) := (ρ a.1⁻¹).comp (Df a)
  have hleft : Continuous (fun a : G × E => ρ a.1⁻¹) :=
    hρ.comp continuous_fst.inv
  have hcont : ContinuousOn Dq ((univ : Set G) ×ˢ U) := by
    unfold Dq
    simp only [← ContinuousLinearMap.compL_apply]
    exact ((ContinuousLinearMap.compL ℝ E E E).continuous.comp hleft).continuousOn.clm_apply hD
  have hq (g : G) (x : E) (hx : x ∈ U) : HasFDerivAt (q g) (Dq (g,x)) x :=
    (ρ g⁻¹).hasFDerivAt.comp x (hder g x hx)
  have hId (g : G) : Dq (g,p) = ContinuousLinearMap.id ℝ E := by
    change (ρ g⁻¹) * (Df (g,p)) = 1
    rw [htan, ← map_mul, inv_mul_cancel, map_one]
  have hi (x : E) (hx : x ∈ U) : Integrable (fun g => q g x) μ :=
    ((hρ.comp continuous_inv).clm_apply (hc x hx)).integrable_of_hasCompactSupport
      isClosed_closure.isCompact
  exact compactAverage_hasStrictFDerivAt_id μ q Dq p hU hp hcont hq hId hi

/-- The local IFT chart is exactly the normalized Bochner average on its source.
Its coordinate change intertwines each local group germ with the tangent map. -/
theorem compactChartAverage_local_linearization
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    (ρ : G →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (f : G → E → E) (Df : G × E → E →L[ℝ] E)
    (p : E) {U : Set E} (hU : IsOpen U) (hp : p ∈ U)
    (hD : ContinuousOn Df ((univ : Set G) ×ˢ U))
    (hder : ∀ (g : G) (x : E), x ∈ U → HasFDerivAt (f g) (Df (g,x)) x)
    (hc : ∀ x ∈ U, Continuous (fun g => f g x))
    (htan : ∀ g : G, Df (g,p) = ρ g)
    (hfix : ∀ g : G, f g p = p)
    (hmul : ∀ h : G, ∀ᶠ x in 𝓝 p, ∀ g : G, f g (f h x) = f (g*h) x) :
    ∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧
      (∀ x ∈ e.source, e x = compactChartAverage μ ρ f x) ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id ℝ E) p ∧
      ∀ h : G, ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ f h x ∈ e.source ∧
        e (f h x) = ρ h (e x) := by
  let F := compactChartAverage μ ρ f
  have hF := compactChartAverage_hasStrictFDerivAt μ ρ hρ f Df p hU hp hD hder hc htan
  have hd : HasStrictFDerivAt F
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p := hF
  let e := hd.toOpenPartialHomeomorph F
  have he : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e,he,fun _ _ => rfl,hF,?_⟩
  intro h
  have hs : e.source ∈ 𝓝 p := e.open_source.mem_nhds he
  have hcb := (hder h p hp).continuousAt
  have hf : Tendsto (f h) (𝓝 p) (𝓝 p) := by
    rw [ContinuousAt,hfix h] at hcb
    exact hcb
  filter_upwards [hs, hf hs, hU.mem_nhds hp, hmul h] with x hxs hxfs hxu hm
  refine ⟨hxs,hxfs,?_⟩
  have hi : Integrable (fun g => ρ g⁻¹ (f g x)) μ :=
    ((hρ.comp continuous_inv).clm_apply (hc x hxu)).integrable_of_hasCompactSupport
      isClosed_closure.isCompact
  exact compactChartAverage_equivariant μ ρ f x h hi hm

end CannasHarness.NativeDelzant

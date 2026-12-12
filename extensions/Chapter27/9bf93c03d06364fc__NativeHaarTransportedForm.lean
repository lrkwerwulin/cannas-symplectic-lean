import CannasHarness.NativeEquivariantFormPullback
import CannasHarness.NativeHaarActualC2

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Manifold

namespace CannasHarness.NativeHaarTransportedForm
open NativeChartOrbitRealization NativeMultiChartHaarDerivative NativeHaarActualC2
open NativeMoserCompactEquivariant NativeUniformMoserNondegeneracy
open NativeEquivariantFormPullback

variable {M E G P : Type*}
  [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [Group G] [MulAction G M] [TopologicalSpace G]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ChartedSpace P G]
  [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, P) 2 G]

local notation "IE" => 𝓘(ℝ, E)
local notation "IP" => 𝓘(ℝ, P)

/-- The form in the actual Haar coordinates, on one invariant open
neighborhood of the fixed point. Its value at the center is the original
value because the derivative of this actual chart is the identity there. -/
theorem haar_equivariant_transportedForm
    [CompactSpace G] [ContinuousSMul G M] [CompleteSpace E]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (hi : ContMDiff IP IP 2 (fun g : G ↦ g⁻¹))
    (ha : ContMDiff (ModelWithCorners.prod IP IE) IE 2 (fun q : G × M ↦ q.1 • q.2))
    (p : M) (hfix : ∀ g : G, g • p = p)
    (ρ : G →* (E ≃L[ℝ] E)) (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (hrep : ∀ g : G, (ρ g).toContinuousLinearMap =
      (show E →L[ℝ] E from mfderiv IE IE (fun q : M ↦ g • q) p))
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulLeftInvariant μ] (hmass : μ univ = 1)
    (B : E → Form E) (hB : ContDiffOn ℝ 1 B (coordinateWindow (G := G) (chartAt E p)))
    (hskew : ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b, B x a b = -B x b a)
    (hclosed : ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b c,
      fderiv ℝ B x a b c + fderiv ℝ B x b c a + fderiv ℝ B x c a b = 0)
    (hpres : ∀ g : G, ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b,
      B (chartOrbit (chartAt E p) (x,g))
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x a)
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x b) = B x a b) :
    let c := chartAt E p
    let F : E → E := fun x => ∫ g, ρ g (chartOrbit c (x,g)) ∂μ
    ∃ (e : OpenPartialHomeomorph E E) (U : Set E),
      (e : E → E) = F ∧ c p ∈ e.source ∧ IsOpen U ∧ F (c p) ∈ U ∧ U ⊆ e.target ∧
      (∀ g : G, MapsTo (ρ g) U U) ∧
      (∀ g : G, ρ g (F (c p)) = F (c p)) ∧
      ContDiffOn ℝ 2 (e.symm : E → E) U ∧
      (∀ x ∈ U, ∀ g : G,
        e.symm (ρ g x) = chartOrbit c (e.symm x,g⁻¹)) ∧
      let B' := pullback (e.symm : E → E) B
      ContDiffOn ℝ 1 B' U ∧ B' (F (c p)) = B (c p) ∧
      (∀ x ∈ U, ∀ a b, B' x a b = -B' x b a) ∧
      (∀ x ∈ U, ∀ a b c,
        fderiv ℝ B' x a b c + fderiv ℝ B' x b c a + fderiv ℝ B' x c a b = 0) ∧
      (∀ g : G, ∀ x ∈ U, ∀ a b, B' (ρ g x) (ρ g a) (ρ g b) = B' x a b) := by
  let c : OpenPartialHomeomorph M E := chartAt E p
  let F : E → E := fun x => ∫ g, ρ g (chartOrbit c (x,g)) ∂μ
  let W := coordinateWindow (G := G) c
  have hWo : IsOpen W := coordinateWindow_open (G := G) c
  obtain ⟨e, he, hp, hwindow, hequiv, hinv, _, _, V, hVo, hpV, hVt, hVs⟩ :=
    equivariantChart_actualOrbit_two hi ha p hfix ρ hρ hrep μ hmass
  change (e : E → E) = F at he
  change F (c p) ∈ V at hpV
  have hpW : c p ∈ W := hwindow hp
  have hFp (g : G) : ρ g (F (c p)) = F (c p) := by
    have h := (hequiv (c p) hp g⁻¹).2
    rw [chartOrbit_fixed c (mem_chart_source E p) hfix, inv_inv, he] at h
    exact h.symm
  let U := orbitWindow (fun g => ρ g) V
  have hjoint : Continuous (fun q : G × E => ρ q.1 q.2) :=
    (hρ.comp continuous_fst).clm_apply continuous_snd
  have hUo : IsOpen U := orbitWindow_open (fun g => ρ g) hjoint (S := V) hVo
  have hUc : F (c p) ∈ U := fun g => (hFp g).symm ▸ hpV
  have hUV : U ⊆ V := orbitWindow_subset (fun g => ρ g)
    (fun x => by rw [map_one]; rfl)
  have hUs (g : G) : MapsTo (ρ g) U U :=
    orbitWindow_stable (fun g => ρ g) (fun g h x => by rw [map_mul]; rfl) g
  have hUt : U ⊆ e.target := hUV.trans hVt
  have hf : ContDiffOn ℝ 2 (e.symm : E → E) U := hVs.mono hUV
  have hmaps : MapsTo (e.symm : E → E) U W :=
    fun y hy => hwindow (e.map_target (hUt hy))
  have heq (x : E) (hx : x ∈ U) (g : G) :
      e.symm (ρ g x) = chartOrbit c (e.symm x,g⁻¹) := by
    simpa only [inv_inv] using (hinv x (hUt hx) g⁻¹).2
  have hdiff (g : G) (y : E) (hy : y ∈ W) :
      DifferentiableAt ℝ (fun x => chartOrbit c (x,g)) y := by
    obtain ⟨C⟩ := localC2Chart_actualOrbit hi ha p (q := (y,g)) hy
    exact (chart_slice_hasFDerivAt C.toLocalProductChart C.hx C.hg).differentiableAt
  have hi1 : ContMDiff IP IP 1 (fun g : G ↦ g⁻¹) := hi.of_le (by decide)
  have ha1 : ContMDiff (ModelWithCorners.prod IP IE) IE 1 (fun q : G × M ↦ q.1 • q.2) :=
    ha.of_le (by decide)
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) (c p) := by
    apply weighted_average_of_local_charts (P := P) ρ hρ (chartOrbit c) μ hmass hWo hpW
    · intro q hq
      exact NativeActionProductCharts.localProductChart_actualOrbit hi1 ha1 p hq.1
    · exact NativeStabilizerChartDerivative.central_derivative_from_tangent_representation p hfix
        (NativeStabilizerChartDerivative.actionSlice_mdifferentiableAt IP ha1 p) ρ hrep
  have hval : e (c p) = F (c p) := congrFun he (c p)
  have hsi : e.symm (F (c p)) = c p := by rw [← hval, e.left_inv hp]
  have hdi : HasFDerivAt (e.symm : E → E) (ContinuousLinearMap.id ℝ E) (F (c p)) :=
    e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ E) (hUt hUc)
      (by rw [he, hsi]; exact hd)
  have hc : pullback (e.symm : E → E) B (F (c p)) = B (c p) := by
    ext a b
    rw [pullback_apply, hsi, hdi.fderiv]
    rfl
  refine ⟨e,U,he,hp,hUo,hUc,hUt,hUs,hFp,hf,heq,pullback_contDiffOn hUo hf hB hmaps,hc,?_,?_,?_⟩
  · intro x hx a b
    exact hskew _ (hmaps hx) _ _
  · exact pullback_closed hUo hWo hf hB hmaps hskew hclosed
  · intro g x hx a b
    exact pullback_covariant_nonlinear hUo (hf.differentiableOn (by decide)) hmaps
      (ρ g) (fun y => chartOrbit c (y,g⁻¹)) (hUs g) (hdiff g⁻¹)
      (fun z hz => heq z hz g) (hpres g⁻¹) x hx a b

end CannasHarness.NativeHaarTransportedForm

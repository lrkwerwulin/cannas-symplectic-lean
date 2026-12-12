import CannasHarness.Chapter07PencilChartEquations

/-! Native global Moser transport on the original compact manifold.
The spatial variational equation, both tensor directions and the
closed-time endpoint passage are proved from an actual smooth isotopy
solving the actual inverse-contraction field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07GlobalPencilTransport
open Ch16BanyagaPencil Ch07PencilMoserField Ch07TwoFormVariation Ch07PencilChartEquations
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch10GrayMoserFieldsRepair
open Ch10GrayCoordinateVariationRepair Ch10GrayFlowCoordinateRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I₀" => Ioo (0:ℝ) 1

omit [FiniteDimensional ℝ E] in
theorem flowCoordinate_eval₂ (ρ : Isotopy E M) (w : Form E M 2) (p c : M)
    {t : ℝ} {x : M} (hx : x∈(chartAt E p).source)
    (hc : ρ.atTime t x∈(chartAt E c).source) (u v : E) :
    twoToBilin (w.inChart c (flowCoordinate ρ p c (t,chartAt E p x)))
      (dx (flowCoordinate ρ p c) (t,chartAt E p x) (chartDerivative p x u))
      (dx (flowCoordinate ρ p c) (t,chartAt E p x) (chartDerivative p x v)) =
    Form.eval₂ w (ρ.atTime t x)
      (mfderiv IE IE (ρ.atTime t) x u) (mfderiv IE IE (ρ.atTime t) x v) := by
  let e := chartAt E p
  let r := flowPoint ρ p (t,e x)
  have hR : r=ρ.atTime t x := congrArg (fun y : M => ρ.atTime t y) (e.left_inv hx)
  have hr : r∈(chartAt E c).source := hR.symm ▸ hc
  have hdu := flowCoordinate_dx ρ p c (e.map_source hx) hr (chartDerivative p x u)
  have hdv := flowCoordinate_dx ρ p c (e.map_source hx) hr (chartDerivative p x v)
  have hY : flowCoordinate ρ p c (t,e x)=chartAt E c r := rfl
  rw [chartTwoForm_eval,hY,hdu,hdv,(chartAt E c).left_inv hr,
    chartDerivative_left_inv c hr,chartDerivative_left_inv c hr,
    chartDerivative_left_inv p hx,chartDerivative_left_inv p hx,e.left_inv hx,hR]

def observed (w₀ w₁ : SymplecticForm E M) (ρ : Isotopy E M)
    (x : M) (u v : E) (t : ℝ) : ℝ :=
  Form.eval₂ (pencil w₀ w₁ t) (ρ.atTime t x)
    (mfderiv IE IE (ρ.atTime t) x u) (mfderiv IE IE (ρ.atTime t) x v)

private theorem observed_eq_chart_germ (w₀ w₁ : SymplecticForm E M)
    (ρ : Isotopy E M) (x : M) (u v : E) (t : ℝ) :
    let y := chartAt E x x
    let p := ρ.atTime t x
    let f := flowCoordinate ρ x p
    observed w₀ w₁ ρ x u v =ᶠ[𝓝 t] fun s =>
      twoToBilin (chartPencil w₀ w₁ p (s,f (s,y)))
        (dx f (s,y) (chartDerivative x x u)) (dx f (s,y) (chartDerivative x x v)) := by
  let p := ρ.atTime t x
  let c := chartAt E p
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, ρ.atTime s x∈c.source :=
    (isotopy_time_contMDiff ρ x).continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source E p))
  filter_upwards [hnear] with s hs
  exact (flowCoordinate_eval₂ ρ (pencil w₀ w₁ s) x p (mem_chart_source E x) hs u v).symm

theorem observed_continuousOn (w₀ w₁ : SymplecticForm E M)
    (ρ : Isotopy E M) (x : M) (u v : E) :
    ContinuousOn (observed w₀ w₁ ρ x u v) timeInterval := by
  intro t ht
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let a := chartPencil w₀ w₁ p
  let B := fun q : ℝ × E => twoToBilin (a q)
  have hx : x∈e.source := mem_chart_source E x
  have hy : y∈e.target := e.map_source hx
  have hp : p∈c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x (t,y)=p := congrArg (fun z : M => ρ.atTime t z) (e.left_inv hx)
  have hC : f (t,y)∈c.target := c.map_source (hPoint.symm ▸ hp)
  have hF := flowCoordinate_contDiffAt ρ x p (z := (t,y)) hy (hPoint.symm ▸ hp)
  have hJ : ContinuousAt (fun s : ℝ => (s,y)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hF' : ContinuousAt (fun s : ℝ => f (s,y)) t :=
    hF.continuousAt.tendsto.comp hJ.tendsto
  have hP : ContinuousAt (fun s : ℝ => (s,f (s,y))) t :=
    continuous_id.continuousAt.prodMk hF'
  have hT : Tendsto (fun s : ℝ => (s,f (s,y))) (𝓝[timeInterval] t)
      (𝓝[timeInterval ×ˢ c.target] (t,f (t,y))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hP.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    have hU : ∀ᶠ s : ℝ in 𝓝 t, f (s,y)∈c.target :=
      hF'.preimage_mem_nhds (c.open_target.mem_nhds hC)
    filter_upwards [self_mem_nhdsWithin,hU.filter_mono nhdsWithin_le_nhds] with s hs hu
    exact ⟨hs,hu⟩
  have hB : ContinuousWithinAt (fun s : ℝ => B (s,f (s,y))) timeInterval t :=
    ((twoToBilin (F := E)).continuous.continuousAt.comp_continuousWithinAt
      ((chartPencil_joint_smooth w₀ w₁ p (t,f (t,y)) ⟨ht,hC⟩).continuousWithinAt)).tendsto.comp hT
  have hη (z : E) : ContinuousAt (fun s : ℝ => dx f (s,y) z) t :=
    ((hF.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).continuousAt.clm_apply
      continuousAt_const).tendsto.comp hJ.tendsto
  have hObs := (hB.clm_apply (hη (chartDerivative x x u)).continuousWithinAt).clm_apply
    (hη (chartDerivative x x v)).continuousWithinAt
  exact hObs.congr_of_eventuallyEq_of_mem
    ((observed_eq_chart_germ w₀ w₁ ρ x u v t).filter_mono nhdsWithin_le_nhds) ht

theorem observed_hasDerivAt_zero (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (hα : α.IsSmooth)
    (hExact : Form.IsExteriorDerivative (w₀.form-w₁.form) α)
    (ρ : Isotopy E M)
    (hFlow : SolvesIsotopyOn ρ (nativeField w₀ w₁ hW α) I₀)
    (x : M) (u v : E) {t : ℝ} (ht : t∈I₀) :
    HasDerivAt (observed w₀ w₁ ρ x u v) 0 t := by
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let A := chartPencil w₀ w₁ p
  let B := fun q : ℝ × E => twoToBilin (A q)
  let β := fun z : E => -chartCovector α p z
  let X := nativeField w₀ w₁ hW α
  let V := chartField X p
  let q : ℝ × E := (t,y)
  have hx : x∈e.source := mem_chart_source E x
  have hy : y∈e.target := e.map_source hx
  have hp : p∈c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x q=p := congrArg (fun z : M => ρ.atTime t z) (e.left_inv hx)
  have hMap : f q=c p := congrArg (fun z : M => c z) hPoint
  have hr : f q∈c.target := hMap.symm ▸ c.map_source hp
  have hP0 := flowPoint_contMDiffAt ρ x (z := q) hy
  have hF := flowCoordinate_contDiffAt ρ x p (z := q) hy (hPoint.symm ▸ hp)
  have hY : ∀ᶠ z : ℝ × E in 𝓝 q, z.2∈e.target :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy)
  have hT : ∀ᶠ z : ℝ × E in 𝓝 q, z.1∈I₀ :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have hC : ∀ᶠ z : ℝ × E in 𝓝 q, flowPoint ρ x z∈c.source :=
    hP0.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hPoint.symm ▸ hp))
  have hODE : dt f =ᶠ[𝓝 q] fun z => V (z.1,f z) := by
    filter_upwards [hY,hT,hC] with z hz hzt hzc
    rcases z with ⟨s,z⟩
    let r := flowPoint ρ x (s,z)
    rw [flowCoordinate_dt ρ x p hz hzc]
    change chartDerivative p r (show E from mfderiv IR IE (fun s' : ℝ => flowPoint ρ x (s',z)) s (1:ℝ)) =
      chartDerivative p (c.symm (c r)) (show E from X s (c.symm (c r)))
    rw [c.left_inv hzc]
    exact congrArg (fun z : E => chartDerivative p r z) (hFlow s hzt (e.symm z))
  have hi : t∈timeInterval := ⟨ht.1.le,ht.2.le⟩
  have hN : timeInterval ×ˢ c.target∈𝓝 (t,f q) := by
    have hN' : I₀ ×ˢ c.target∈𝓝 (t,f q) :=
      (isOpen_Ioo.prod c.open_target).mem_nhds ⟨ht,hr⟩
    exact Filter.mem_of_superset hN' (fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩)
  have hA : DifferentiableAt ℝ A (t,f q) :=
    ((chartPencil_joint_smooth w₀ w₁ p).contDiffAt hN).differentiableAt (by simp)
  have hTB : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,f q)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (twoToBilin (F := E))
  have hB : DifferentiableAt ℝ B (t,f q) :=
    (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (G := E →L[ℝ] E →L[ℝ] ℝ) (t,f q) hTB hA.hasFDerivAt).differentiableAt
  have hV : DifferentiableAt ℝ V (t,f q) :=
    (((nativeField_smooth_on_closed_time w₀ w₁ hW α hα) p).contDiffAt hN).differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ β (f q) :=
    ((unbundleOne (E := E)).differentiableAt.comp _ 
      (((hα p).contDiffAt (c.open_target.mem_nhds hr)).differentiableAt (by simp))).neg
  have hContraction : (fun z : E => twoToBilin (A (t,z)) (V (t,z))) =ᶠ[𝓝 (f q)] fun z => -β z := by
    filter_upwards [c.open_target.mem_nhds hr] with z hz
    apply ContinuousLinearMap.ext
    intro b
    change twoToBilin (chartPencil w₀ w₁ p (t,z))
      (chartField (nativeField w₀ w₁ hW α) p (t,z)) b = -(-chartCovector α p z b)
    rw [neg_neg]
    exact native_contraction_in_chart w₀ w₁ hW α p t hi hz b
  have hCancel := actual_moser_cancellation A β V t (f q) hA hβ hV
    (chartPencil_closed w₀ w₁ p t hr) hContraction
    (fun a b => chartPencil_time_exact w₀ w₁ α hα hExact p t hr a b)
    (dx f q (chartDerivative x x u)) (dx f q (chartDerivative x x v))
  have hLocal := coordinate_twoForm_pullback_hasDerivAt B V f (q := q) hF hB hV hODE
    (chartDerivative x x u) (chartDerivative x x v)
  exact (hLocal.congr_deriv hCancel).congr_of_eventuallyEq (observed_eq_chart_germ w₀ w₁ ρ x u v t)

#print axioms observed_continuousOn
#print axioms observed_hasDerivAt_zero
end CannasHarness.Smooth.Ch07GlobalPencilTransport

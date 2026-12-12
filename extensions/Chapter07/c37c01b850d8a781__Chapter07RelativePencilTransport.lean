import CannasHarness.Chapter07RelativeChartMoserEquations
import CannasHarness.Chapter16BanyagaComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativePencilTransport
open Ch16BanyagaPencil Ch07TwoFormVariation Ch07PencilChartEquations Ch07GlobalPencilTransport
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch10GrayCoordinateVariationRepair
open Ch10GrayFlowCoordinateRepair Ch07RelativeInverseContraction Ch07RelativeMoserFieldSmooth
open Ch07NativePencilOpen Ch07ActualRelativeMoserFlow Ch07RelativeChartMoserEquations
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I₀" => Ioo (0 : ℝ) 1

theorem observed_eq_chart_germ (w₀ w₁ : SymplecticForm E M)
    (ρ : Isotopy E M) (x : M) (u v : E) (t : ℝ) :
    let y := chartAt E x x
    let p := ρ.atTime t x
    let f := flowCoordinate ρ x p
    observed w₀ w₁ ρ x u v =ᶠ[𝓝 t] fun s=>
      twoToBilin (chartPencil w₀ w₁ p (s,f (s,y)))
        (dx f (s,y) (chartDerivative (E := E) x x u))
        (dx f (s,y) (chartDerivative (E := E) x x v)) := by
  let p := ρ.atTime t x
  let c := chartAt E p
  have hnear : ∀ᶠ s : ℝ in 𝓝 t,ρ.atTime s x∈c.source :=
    (isotopy_time_contMDiff ρ x).continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source E p))
  filter_upwards [hnear] with s hs
  exact (flowCoordinate_eval₂ ρ (pencil w₀ w₁ s) x p (mem_chart_source E x) hs u v).symm

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Actual two-form transport derivative on the SAME constructed
initial neighborhood. The ODE identity is a genuine spacetime germ,
including initial-point variations, not merely a single curve. Only
local primitive smoothness/native exactness and trajectory-contained
original pencil nondegeneracy are used. -/
theorem observed_hasDerivAt_zero (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) (D : RelativeMoserFlowData S w₀ w₁)
    (x : M) (hxin : x∈D.initialDomain) (u v : E) {t : ℝ} (ht : t∈I₀) :
    HasDerivAt (observed w₀ w₁ D.isotopy x u v) 0 t := by
  let ρ := D.isotopy
  let α := D.primitive
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let A := chartPencil w₀ w₁ p
  let B := fun q : ℝ×E=>twoToBilin (A q)
  let β := chartCovector α p
  let G := Ch07RelativeMoserFieldSmooth.chartField w₀ w₁ α p
  let q : ℝ×E := (t,y)
  have hx : x∈e.source := mem_chart_source E x
  have hy : y∈e.target := e.map_source hx
  have hp : p∈c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x q=p :=
    congrArg (fun z : M=>ρ.atTime t z) (e.left_inv hx)
  have hMap : f q=c p := congrArg (fun z : M=>c z) hPoint
  have hr : f q∈c.target := hMap.symm ▸ c.map_source hp
  have hP0 := flowPoint_contMDiffAt ρ x (z := q) hy
  have hF := flowCoordinate_contDiffAt ρ x p (z := q) hy (hPoint.symm ▸ hp)
  have hyInit : e.symm y∈D.initialDomain := by
    rw [show e.symm y=x from e.left_inv hx]
    exact hxin
  have hYnb : e.target∩e.symm⁻¹' D.initialDomain∈𝓝 y :=
    (e.isOpen_inter_preimage_symm D.open_initialDomain).mem_nhds ⟨hy,hyInit⟩
  have hInitial : ∀ᶠ z : ℝ×E in 𝓝 q,
      z.2∈e.target ∧ e.symm z.2∈D.initialDomain :=
    (continuous_snd.continuousAt (x := q)).preimage_mem_nhds hYnb
  have hT : ∀ᶠ z : ℝ×E in 𝓝 q,z.1∈I₀ :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have hC : ∀ᶠ z : ℝ×E in 𝓝 q,flowPoint ρ x z∈c.source :=
    hP0.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hPoint.symm ▸ hp))
  have hODE : dt f =ᶠ[𝓝 q] fun z=>G (z.1,f z) := by
    filter_upwards [hInitial,hT,hC] with z hzi hzt hzc
    rcases z with ⟨s,z⟩
    let r := flowPoint ρ x (s,z)
    rw [flowCoordinate_dt ρ x p hzi.1 hzc]
    change chartDerivative (E := E) p r
      (show E from mfderiv IR IE (fun s' : ℝ=>flowPoint ρ x (s',z)) s (1 : ℝ))=
      G (s,c r)
    have hEq := D.original_equation s ⟨hzt.1.le,hzt.2.le⟩ (e.symm z) hzi.2
    have hNd := D.original_nondegenerate s ⟨hzt.1.le,hzt.2.le⟩ (e.symm z) hzi.2
    exact (congrArg (fun z : E=>chartDerivative (E := E) p r z) hEq).trans
      (field_in_coordinates w₀ w₁ α p s r hzc hNd)
  have hi : t∈timeInterval := ⟨ht.1.le,ht.2.le⟩
  have hN : timeInterval×ˢc.target∈𝓝 (t,f q) := by
    have hN' : I₀×ˢc.target∈𝓝 (t,f q) :=
      (isOpen_Ioo.prod c.open_target).mem_nhds ⟨ht,hr⟩
    exact Filter.mem_of_superset hN' (fun _ h=>⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩)
  have hA : DifferentiableAt ℝ A (t,f q) :=
    ((chartPencil_joint_smooth w₀ w₁ p).contDiffAt hN).differentiableAt (by simp)
  have hTB : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,f q)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ]ℝ)
      (F := E→L[ℝ]E→L[ℝ]ℝ) (twoToBilin (F := E))
  have hB : DifferentiableAt ℝ B (t,f q) :=
    (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ×E) (F := E [⋀^Fin 2]→L[ℝ]ℝ)
      (G := E→L[ℝ]E→L[ℝ]ℝ) (t,f q) hTB hA.hasFDerivAt).differentiableAt
  have hPrimitivePoint : p∈D.formDomain := D.stays t hi x hxin
  have hUy : c.symm (f q)∈D.formDomain := by rw [hMap,c.left_inv hp]; exact hPrimitivePoint
  have hNd : pointNondegenerate (pencil w₀ w₁ t) (c.symm (f q)) := by
    rw [hMap,c.left_inv hp]
    exact D.original_nondegenerate t hi x hxin
  have hG : DifferentiableAt ℝ G (t,f q) :=
    (chartField_smoothAt w₀ w₁ α D.formDomain D.open_formDomain D.primitive_smooth
      p t (f q) hr hUy hNd).differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ β (f q) :=
    ((chartCovector_contDiffOn α D.primitive_smooth p).contDiffAt
      ((c.isOpen_inter_preimage_symm D.open_formDomain).mem_nhds ⟨hr,hUy⟩)).differentiableAt (by simp)
  have hJ : ContinuousAt (fun z : E=>(t,c.symm z)) (f q) :=
    continuousAt_const.prodMk (c.symm.continuousAt hr)
  have hDomain : ∀ᶠ z : E in 𝓝 (f q),
      (t,c.symm z)∈fieldDomain w₀ w₁ D.formDomain :=
    hJ ((fieldDomain_open w₀ w₁ D.formDomain D.open_formDomain).mem_nhds ⟨hUy,hNd⟩)
  have hContraction :
      (fun z : E=>twoToBilin (A (t,z)) (G (t,z))) =ᶠ[𝓝 (f q)] fun z=> -β z := by
    filter_upwards [c.open_target.mem_nhds hr,hDomain] with z hz hdz
    apply ContinuousLinearMap.ext
    intro b
    exact chart_negative_contraction w₀ w₁ α p t z hz hdz.2 b
  have hTime (a b : E) :
      fderiv ℝ B (t,f q) (1,0) a b=
        fderiv ℝ β (f q) a b-fderiv ℝ β (f q) b a := by
    change fderiv ℝ (fun z : ℝ×E=>twoToBilin (chartPencil w₀ w₁ p z)) (t,f q) (1,0) a b=
      fderiv ℝ (chartCovector α p) (f q) a b-fderiv ℝ (chartCovector α p) (f q) b a
    rw [hMap]
    exact chart_time_exact_at_center w₀ w₁ α D.formDomain D.open_formDomain D.primitive_smooth
      D.primitive_diff p hPrimitivePoint t a b
  have hCancel := actual_moser_cancellation A β G t (f q) hA hβ hG
    (chartPencil_closed w₀ w₁ p t hr) hContraction hTime
    (dx f q (chartDerivative (E := E) x x u)) (dx f q (chartDerivative (E := E) x x v))
  have hLocal := coordinate_twoForm_pullback_hasDerivAt B G f (q := q) hF hB hG hODE
    (chartDerivative (E := E) x x u) (chartDerivative (E := E) x x v)
  exact (hLocal.congr_deriv hCancel).congr_of_eventuallyEq
    (observed_eq_chart_germ w₀ w₁ ρ x u v t)

theorem scalar_constant_closed (f : ℝ→ℝ) (hf : ContinuousOn f timeInterval)
    (hd : ∀ s∈I₀,HasDerivAt f 0 s) (t : ℝ) (ht : t∈timeInterval) : f t=f 0 := by
  rcases eq_or_lt_of_le ht.1 with hz | hpos
  · exact congrArg f hz.symm
  have hcc : Icc (0 : ℝ) t⊆timeInterval := Icc_subset_Icc_right ht.2
  have hoo : Ioo (0 : ℝ) t⊆I₀ := Ioo_subset_Ioo_right ht.2
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _=>(0 : ℝ)) hpos
    (hf.mono hcc) (fun z hz=>hd z (hoo hz))
  have hh : (f t-f 0)/(t-0)=0 := he.symm
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (sub_ne_zero.mpr hpos.ne'))

/-- Genuine native pullback tensor equality on the SAME actual common
initial domain, for every original closed-unit time INCLUDING0 and1.
No global primitive, cohomology witness, compact ambient M or globally
nondegenerate path has been inserted. -/
theorem actual_relative_pencil_transport (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) (D : RelativeMoserFlowData S w₀ w₁)
    (t : ℝ) (ht : t∈timeInterval) (x : M) (hx : x∈D.initialDomain) :
    (pencil w₀ w₁ t).pullback (D.isotopy.atTime t) x=w₀.form x := by
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs=![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  have H := scalar_constant_closed (observed w₀ w₁ D.isotopy x (vs 0) (vs 1))
    (observed_continuousOn w₀ w₁ D.isotopy x (vs 0) (vs 1))
    (fun s hs=>observed_hasDerivAt_zero S w₀ w₁ D x hx (vs 0) (vs 1) hs) t ht
  rw [Ch16BanyagaComplete.observed_zero] at H
  change ((pencil w₀ w₁ t (D.isotopy.atTime t x)).compContinuousLinearMap
    (mfderiv IE IE (D.isotopy.atTime t) x)) ![vs 0,vs 1]=_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hvec : (fun i : Fin 2=>mfderiv IE IE (D.isotopy.atTime t) x (![vs 0,vs 1] i))=
      ![mfderiv IE IE (D.isotopy.atTime t) x (vs 0),mfderiv IE IE (D.isotopy.atTime t) x (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  change (pencil w₀ w₁ t (D.isotopy.atTime t x))
    (fun i=>mfderiv IE IE (D.isotopy.atTime t) x (![vs 0,vs 1] i))=_
  rw [hvec]
  exact H

#print axioms observed_hasDerivAt_zero
#print axioms scalar_constant_closed
#print axioms actual_relative_pencil_transport
end CannasHarness.Smooth.Ch07RelativePencilTransport

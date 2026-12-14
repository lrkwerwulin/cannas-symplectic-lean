import CannasHarness.Chapter30ActualNativePrincipalHaarKernel

/-! The actual positive unit-period chart on a genuine principal
patch sends the literal product measure to the Haar-lift restriction.
The proof works for all target Borel sets on the total manifold,
including nonrectangular sets, and is independent of initial phase. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar Ch27ClosedLiftLattice
open scoped Ch30ActualPhaseHaar

variable {E F P B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace E B]
  [TopologicalSpace P] [ChartedSpace F P] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace P] [BorelSpace P] [CompactSpace B]
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=E) π act
variable (A : BookNativeStockCircleAtlas (E:=E) π act) (hInv : ∀ g z,π (act.action g z)=π z)

include A

def actualNativePrincipalPatchClockMap (i : A.cover.Index) (g : Circle)
    (x : (A.cover.opens i)×ℝ) : P :=
  bookNativeStockPeriodOrbit act (act.action g (A.sec i x.1.val)) x.2

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P] [CompactSpace B] in
theorem actual_native_principal_patch_clock_map_continuous (i : A.cover.Index) (g : Circle) :
    Continuous (actualNativePrincipalPatchClockMap A i g) := by
  have hs : Continuous (fun q : A.cover.opens i=>A.sec i q.val) :=
    continuousOn_iff_continuous_restrict.mp (A.secSmooth i).continuousOn
  have hg : Continuous (fun x : (A.cover.opens i)×ℝ => act.action g (A.sec i x.1.val)) :=
    act.smooth.continuous.comp (continuous_const.prodMk (hs.comp continuous_fst))
  exact act.smooth.continuous.comp ((actual_book_circle_exp_smooth.continuous.comp continuous_snd).prodMk hg)

include hInv in
theorem actual_native_principal_Haar_lift_on_full_period_patch (i : A.cover.Index) (g : Circle)
    (s : ℝ) (ν : Measure (A.cover.opens i)) :
    Measure.map (actualNativePrincipalPatchClockMap A i g)
      (ν.prod (volume.restrict (Ioc s (s+1)))) =
    actualNativePrincipalHaarLift A (Measure.map Subtype.val ν) := by
  let φ := actualNativePrincipalPatchClockMap A i g
  let θ := (volume : Measure ℝ).restrict (Ioc s (s+1))
  have hφ : Measurable φ := (actual_native_principal_patch_clock_map_continuous A i g).measurable
  have hK := actual_native_principal_Haar_kernel_measurable A hInv
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hφ hT,Measure.prod_apply (hφ hT),actualNativePrincipalHaarLift,
    Measure.bind_apply hT hK.aemeasurable]
  change _ = ∫⁻ a, ((fun m : Measure P=>m T) ∘ actualNativePrincipalHaarKernel A) a
    ∂Measure.map Subtype.val ν
  rw [lintegral_map ((Measure.measurable_coe hT).comp hK) measurable_subtype_coe]
  apply lintegral_congr
  intro q
  let z := A.sec i q.val
  let x := act.action g z
  have hc : Measurable (fun t : ℝ=>φ (q,t)) := hφ.comp measurable_prodMk_left
  change θ ((fun t : ℝ=>φ (q,t)) ⁻¹' T) = actualNativePrincipalHaarKernel A q.val T
  rw [←Measure.map_apply hc hT]
  change Measure.map (bookNativeStockPeriodOrbit act x) θ T=_
  rw [book_native_stock_orbit_pushforward_shifted_cell act x s,
    book_native_stock_fiber_haar_initial_phase act g z,
    actual_native_principal_Haar_kernel_eq_section A hInv i _ q.property]

include hInv in
theorem actual_native_principal_Haar_lift_restrict_saturated
    (ν : Measure B) (U : Set B) (hU : MeasurableSet U) :
    actualNativePrincipalHaarLift A (ν.restrict U) =
      (actualNativePrincipalHaarLift A ν).restrict (π ⁻¹' U) := by
  classical
  let K := actualNativePrincipalHaarKernel A
  have hK := actual_native_principal_Haar_kernel_measurable A hInv
  have hp := A.projectionSmooth.continuous.measurable
  apply Measure.ext
  intro T hT
  rw [Measure.restrict_apply hT, actualNativePrincipalHaarLift,actualNativePrincipalHaarLift,
    Measure.bind_apply hT hK.aemeasurable,Measure.bind_apply (hT.inter (hp hU)) hK.aemeasurable,
    ←lintegral_indicator hU]
  apply lintegral_congr
  intro q
  let z := A.sec (Classical.choose (A.cover.covers q)) q
  have hZ : π z=q := A.secProject _ _ (Classical.choose_spec (A.cover.covers q))
  let g := fun a : Circle=>act.action a z
  have hg : Measurable g := (book_native_stock_orbit_phase_smooth act z).continuous.measurable
  have he : (π ∘ g) ⁻¹' U = if q∈U then univ else ∅ := by
    have heq : π∘g=fun _=>q := funext fun a=>(hInv a z).trans hZ
    rw [heq]
    by_cases hq : q∈U <;> ext a <;> simp [hq]
  change U.indicator (fun q=>K q T) q=K q (T∩π⁻¹' U)
  change U.indicator (fun q=>K q T) q =
    Measure.map g actualUnitPeriodCircleMeasure (T∩π⁻¹' U)
  rw [Measure.map_apply hg (hT.inter (hp hU)), preimage_inter,←preimage_comp,he]
  by_cases hq : q∈U
  · rw [if_pos hq,inter_univ,Set.indicator_of_mem hq]
    change Measure.map g actualUnitPeriodCircleMeasure T=_
    rw [Measure.map_apply hg hT]
  · rw [if_neg hq,inter_empty,measure_empty,Set.indicator_of_notMem hq]

variable {X : Type*} [MeasurableSpace X]

include hInv in
/-- Any genuine measurable coordinates over the whole chosen Borel
base piece, with exact base measure transport, give the original
total-space Borel measure on its full saturated preimage.
The phase width is exactly one, with actual arbitrary phase origin. -/
theorem actual_native_principal_Haar_lift_exact_base_coordinate_transport
    (i : A.cover.Index) (g : Circle) (s : ℝ) (ν : Measure B) (ν₀ : Measure X)
    [SFinite ν₀] (U : Set B) (hU : MeasurableSet U)
    (x : X→A.cover.opens i) (hx : Measurable x)
    (hmeas : Measure.map ((Subtype.val : A.cover.opens i→B) ∘ x) ν₀ = ν.restrict U) :
    Measure.map (fun z : X×ℝ=>actualNativePrincipalPatchClockMap A i g (x z.1,z.2))
      (ν₀.prod (volume.restrict (Ioc s (s+1)))) =
    (actualNativePrincipalHaarLift A ν).restrict (π ⁻¹' U) := by
  let θ := (volume : Measure ℝ).restrict (Ioc s (s+1))
  let φ := actualNativePrincipalPatchClockMap A i g
  have hφ := (actual_native_principal_patch_clock_map_continuous A i g).measurable
  have hm : Measurable (Prod.map x (id : ℝ→ℝ)) := hx.prodMap measurable_id
  change Measure.map (φ∘Prod.map x id) (ν₀.prod θ)=_
  rw [←Measure.map_map hφ hm,←Measure.map_prod_map ν₀ θ hx measurable_id,Measure.map_id,
    actual_native_principal_Haar_lift_on_full_period_patch A hInv i g s,
    Measure.map_map measurable_subtype_coe hx,hmeas,
    actual_native_principal_Haar_lift_restrict_saturated A hInv ν U hU]

#print axioms actual_native_principal_patch_clock_map_continuous
#print axioms actual_native_principal_Haar_lift_on_full_period_patch
#print axioms actual_native_principal_Haar_lift_restrict_saturated
#print axioms actual_native_principal_Haar_lift_exact_base_coordinate_transport
end CannasHarness.Smooth.Ch30ActualPrincipalOdd

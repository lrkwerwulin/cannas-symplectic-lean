import CannasHarness.Chapter30ActualNativePrincipalFiberHaarIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-! A globally measurable probability kernel on the literal fibers of
an actual smooth principal circle atlas. The genuine local phase maps
agree on overlaps, giving a reference Borel measure on the total space.
No source chart, partition, or whole measure is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Filter Function Topology Manifold MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar Ch27ClosedLiftLattice
open scoped Ch30ActualPhaseHaar

variable {E F P B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace E B]
  [TopologicalSpace P] [ChartedSpace F P] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace P] [BorelSpace P]
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=E) π act
variable (A : BookNativeStockCircleAtlas (E:=E) π act)
include A
variable (hInv : ∀ g z,π (act.action g z)=π z)

def actualNativePrincipalHaarKernel (q : B) : Measure P :=
  bookNativeStockFiberHaar act (A.sec (Classical.choose (A.cover.covers q)) q)

include hInv in
omit [MeasurableSpace B] [BorelSpace B] in
theorem actual_native_principal_Haar_kernel_eq_section
    (i : A.cover.Index) (q : B) (hq : q∈A.cover.opens i) :
    actualNativePrincipalHaarKernel A q = bookNativeStockFiberHaar act (A.sec i q) :=
  A.fiber_haar_sections_overlap hInv (Classical.choose (A.cover.covers q)) i q
    (Classical.choose_spec (A.cover.covers q)) hq

include hInv in
omit [MeasurableSpace B] [BorelSpace B] in
theorem actual_native_principal_Haar_kernel_at_any_fiber_representative (z : P) :
    actualNativePrincipalHaarKernel A (π z) = bookNativeStockFiberHaar act z :=
  (A.fiber_haar_eq_of_same_base hInv
    (A.sec (Classical.choose (A.cover.covers (π z))) (π z)) z
    (A.secProject _ _ (Classical.choose_spec (A.cover.covers (π z)))).symm).symm

omit [MeasurableSpace B] [BorelSpace B] in
theorem actual_native_principal_Haar_kernel_probability (q : B) :
    IsProbabilityMeasure (actualNativePrincipalHaarKernel A q) := by
  let z := A.sec (Classical.choose (A.cover.covers q)) q
  have hm := (book_native_stock_orbit_phase_smooth act z).continuous.measurable
  constructor
  change Measure.map (fun g : Circle => act.action g z) actualUnitPeriodCircleMeasure univ=1
  rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]

def actualNativePrincipalPhaseMap (i : A.cover.Index) (x : (A.cover.opens i)×Circle) : P :=
  act.action x.2 (A.sec i x.1.val)

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P] in
theorem actual_native_principal_phase_map_continuous (i : A.cover.Index) :
    Continuous (actualNativePrincipalPhaseMap A i) :=
  act.smooth.continuous.comp
    (continuous_snd.prodMk
      ((continuousOn_iff_continuous_restrict.mp (A.secSmooth i).continuousOn).comp continuous_fst))

include hInv in
theorem actual_native_principal_Haar_kernel_patch_measurable (i : A.cover.Index) :
    Measurable (fun q : A.cover.opens i => actualNativePrincipalHaarKernel A q.val) := by
  let φ := actualNativePrincipalPhaseMap A i
  have hm := (actual_native_principal_phase_map_continuous A i).measurable
  have hm' := (Measure.measurable_map φ hm).comp
    (Measurable.map_prodMk_left (α:=A.cover.opens i) (ν:=actualUnitPeriodCircleMeasure))
  convert hm' using 1
  funext q
  change actualNativePrincipalHaarKernel A q.val =
    Measure.map φ (Measure.map (Prod.mk q) actualUnitPeriodCircleMeasure)
  rw [Measure.map_map hm measurable_prodMk_left,actual_native_principal_Haar_kernel_eq_section A hInv i _ q.property]
  rfl

omit A [TopologicalSpace B] [BorelSpace B] [BorelSpace P] in
theorem measurable_of_finite_actual_subordinate_cover
    {ι Y : Type*} [MeasurableSpace Y] {f : B→Y}
    (U : ι→Set B) (t : Finset ι)
    (hU : ∀ i,MeasurableSet (U i)) (hC : univ⊆⋃ i∈t,U i)
    (hM : ∀ i,Measurable (fun x : U i=> f x.val)) : Measurable f := by
  intro s hs
  let V (i : ι) := (Subtype.val : U i→B) '' ((fun x : U i=>f x.val) ⁻¹' s)
  have hV (i : ι) : MeasurableSet (V i) := (hU i).subtype_image (hM i hs)
  have hE : f ⁻¹' s = ⋃ i∈t,V i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hC (mem_univ x))
      obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hit,⟨⟨x,hix⟩,hx,rfl⟩⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨_,⟨z,hz,rfl⟩⟩ := mem_iUnion.mp hi
      exact hz
  rw [hE]
  exact t.measurableSet_biUnion (fun i _=>hV i)

include hInv in
theorem actual_native_principal_Haar_kernel_measurable [CompactSpace B] :
    Measurable (actualNativePrincipalHaarKernel A) := by
  have hC : univ⊆⋃ i,A.cover.opens i :=
    fun q _=>mem_iUnion.mpr (A.cover.covers q)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ A.cover.open_opens hC
  exact measurable_of_finite_actual_subordinate_cover A.cover.opens t
    (fun i=>(A.cover.open_opens i).measurableSet) ht
    (actual_native_principal_Haar_kernel_patch_measurable A hInv)

include hInv in
theorem actual_native_principal_Haar_kernel_push_projection (q : B) :
    Measure.map π (actualNativePrincipalHaarKernel A q) = Measure.dirac q := by
  let i := Classical.choose (A.cover.covers q)
  let z := A.sec i q
  have hz : π z=q := A.secProject i q (Classical.choose_spec (A.cover.covers q))
  let f := fun g : Circle=>act.action g z
  have hf : Measurable f := (book_native_stock_orbit_phase_smooth act z).continuous.measurable
  change Measure.map π (Measure.map f actualUnitPeriodCircleMeasure)=_
  rw [Measure.map_map A.projectionSmooth.continuous.measurable hf]
  have hπ : π∘f=fun _=>q := funext (fun g=>(hInv g z).trans hz)
  rw [hπ,Measure.map_const,measure_univ,one_smul]

/-- Borel measure from the actual unit-speed phase/Haar distributions,
not the bare assignment of a base integral value to a form. -/
def actualNativePrincipalHaarLift (ν : Measure B) : Measure P :=
  ν.bind (actualNativePrincipalHaarKernel A)

include hInv in
theorem actual_native_principal_Haar_lift_projects [CompactSpace B] (ν : Measure B) :
    Measure.map π (actualNativePrincipalHaarLift A ν)=ν := by
  classical
  have hm := actual_native_principal_Haar_kernel_measurable A hInv
  have hπ := A.projectionSmooth.continuous.measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hπ hs,actualNativePrincipalHaarLift,Measure.bind_apply (hπ hs) hm.aemeasurable]
  have hK (q : B) : actualNativePrincipalHaarKernel A q (π ⁻¹' s) =
      s.indicator (fun _ : B => (1:ℝ≥0∞)) q := by
    rw [←Measure.map_apply hπ hs,actual_native_principal_Haar_kernel_push_projection A hInv q,
      Measure.dirac_apply' _ hs]
    rfl
  simp only [hK]
  rw [lintegral_indicator hs,lintegral_one,Measure.restrict_apply_univ]

include hInv in
omit [BorelSpace B] in
theorem actual_native_principal_Haar_lift_atlas_independent (A' : BookNativeStockCircleAtlas (E:=E) π act) (ν : Measure B) :
    actualNativePrincipalHaarLift A ν=actualNativePrincipalHaarLift A' ν := by
  apply Measure.bind_congr_right
  refine Eventually.of_forall (fun q=>?_ )
  let z := A'.sec (Classical.choose (A'.cover.covers q)) q
  have hz : π z=q := A'.secProject _ _ (Classical.choose_spec (A'.cover.covers q))
  change actualNativePrincipalHaarKernel A q=bookNativeStockFiberHaar act z
  exact (congrArg (actualNativePrincipalHaarKernel A) hz).symm.trans
    (actual_native_principal_Haar_kernel_at_any_fiber_representative A hInv z)

#print axioms actual_native_principal_Haar_kernel_eq_section
#print axioms actual_native_principal_Haar_kernel_at_any_fiber_representative
#print axioms actual_native_principal_Haar_kernel_probability
#print axioms actual_native_principal_Haar_kernel_patch_measurable
#print axioms measurable_of_finite_actual_subordinate_cover
#print axioms actual_native_principal_Haar_kernel_measurable
#print axioms actual_native_principal_Haar_kernel_push_projection
#print axioms actual_native_principal_Haar_lift_projects
#print axioms actual_native_principal_Haar_lift_atlas_independent
end CannasHarness.Smooth.Ch30ActualPrincipalOdd

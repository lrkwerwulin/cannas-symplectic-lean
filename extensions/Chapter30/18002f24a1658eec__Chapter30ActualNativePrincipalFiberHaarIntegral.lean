import CannasHarness.Chapter30ActualNativeOnePeriodStockPrincipalFibers
import CannasHarness.Chapter30ActualUnitPeriodCircleHaar

/-! On an actual principal fiber the oriented, normalized
one-period connection integral with a Borel weight is integration
against the true circle orbital Haar. The formula uses the true
local sections and agrees on their actual base overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

noncomputable section
open Set Function Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle Ch30ActualPhaseHaar Ch27ClosedLiftLattice
open scoped Ch30ActualPhaseHaar

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

variable (act : SmoothAction StockCircleModel Circle F P)
local notation "Orbit" => bookNativeStockPeriodOrbit act

theorem book_native_stock_orbit_phase_smooth (z : P) :
    ContMDiff IC IP ∞ (fun g : Circle=>act.action g z) :=
  act.smooth.comp (contMDiff_id.prodMk contMDiff_const)

variable [MeasurableSpace P] [BorelSpace P]

def bookNativeStockFiberHaar (z : P) : Measure P :=
  Measure.map (fun g : Circle=>act.action g z) actualUnitPeriodCircleMeasure

theorem book_native_stock_orbit_pushforward_shifted_cell (z : P) (a : ℝ) :
    Measure.map (Orbit z) (volume.restrict (Ioc a (a+1)))=bookNativeStockFiberHaar act z := by
  let g : Circle→P := fun c=>act.action c z
  have hg : Measurable g := (book_native_stock_orbit_phase_smooth act z).continuous.measurable
  change Measure.map (g∘periodOneCircle) (volume.restrict (Ioc a (a+1)))=
    Measure.map g actualUnitPeriodCircleMeasure
  rw [←Measure.map_map hg actual_period_one_circle_continuous.measurable,actual_unit_period_circle_shifted_cell]

theorem book_native_stock_fiber_haar_apply_integral (z : P)
    (f : P→ℝ) (hf : Measurable f) :
    (∫ y, f y ∂(bookNativeStockFiberHaar act z))=
      ∫ g, f (act.action g z) ∂actualUnitPeriodCircleMeasure :=
  integral_map (book_native_stock_orbit_phase_smooth act z).continuous.measurable.aemeasurable
    hf.aestronglyMeasurable

theorem book_native_stock_orbit_weighted_line_integral_eq_haar
    (z : P) (α : Form F P 1) (hNorm : BookNativePeriodOneAlphaNormalized act α)
    (f : P→ℝ) (hf : Measurable f) (a : ℝ) :
    (∫ t in a..a+1,f (Orbit z t)*bookNativeStockOrbitAlphaIntegrand act z α t)=
      ∫ y,f y ∂(bookNativeStockFiberHaar act z) := by
  have he : (fun t=>f (Orbit z t)*bookNativeStockOrbitAlphaIntegrand act z α t)=f∘Orbit z := by
    funext t
    change f (Orbit z t)*bookNativeStockOrbitAlphaIntegrand act z α t=f (Orbit z t)
    rw [book_native_stock_orbit_alpha_integrand_eq_one act z α hNorm,mul_one]
  rw [he,intervalIntegral.integral_of_le (by linarith : a≤a+1),
    ←book_native_stock_orbit_pushforward_shifted_cell act z a]
  exact (integral_map (book_native_stock_period_orbit_smooth act z).continuous.measurable.aemeasurable
      hf.aestronglyMeasurable).symm

theorem book_native_stock_fiber_haar_initial_phase (g : Circle) (z : P) :
    bookNativeStockFiberHaar act (act.action g z)=bookNativeStockFiberHaar act z := by
  let b : Circle→P := fun k=>act.action k z
  let L : Circle→Circle := fun k=>g*k
  have hL : Measurable L := (continuous_const.mul continuous_id).measurable
  have hb : Measurable b := (book_native_stock_orbit_phase_smooth act z).continuous.measurable
  have he : (fun k : Circle=>act.action k (act.action g z))=b ∘ L := by
    funext k
    change act.action k (act.action g z)=act.action (g*k) z
    rw [mul_comm g k,act.mul]
  have hPres : Measure.map L actualUnitPeriodCircleMeasure=actualUnitPeriodCircleMeasure :=
    map_mul_left_eq_self (μ:=actualUnitPeriodCircleMeasure) g
  unfold bookNativeStockFiberHaar
  rw [he,←Measure.map_map hb hL,hPres]

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {π : P→B}
variable {act}
variable (A : BookNativeStockCircleAtlas (E:=E) π act) (hπ : ∀ g p,π (act.action g p)=π p)
include A hπ

theorem BookNativeStockCircleAtlas.fiber_haar_eq_of_same_base (z y : P) (hy : π y=π z) :
    bookNativeStockFiberHaar act y=bookNativeStockFiberHaar act z := by
  obtain ⟨g,_,rfl⟩ := (A.action_bijOn_fiber hπ z).surjOn hy
  exact book_native_stock_fiber_haar_initial_phase act g z

theorem BookNativeStockCircleAtlas.fiber_haar_sections_overlap (i j : A.cover.Index)
    (q : B) (hi : q∈A.cover.opens i) (hj : q∈A.cover.opens j) :
    bookNativeStockFiberHaar act (A.sec i q)=bookNativeStockFiberHaar act (A.sec j q) :=
  A.fiber_haar_eq_of_same_base hπ _ _ ((A.secProject i q hi).trans (A.secProject j q hj).symm)

theorem BookNativeStockCircleAtlas.weighted_line_integral_eq_same_base_section
    (i : A.cover.Index) (q : B) (hi : q∈A.cover.opens i) (z : P) (hz : π z=q)
    (α : Form F P 1) (hNorm : BookNativePeriodOneAlphaNormalized act α)
    (f : P→ℝ) (hf : Measurable f) (a : ℝ) :
    (∫ t in a..a+1,f (Orbit z t)*bookNativeStockOrbitAlphaIntegrand act z α t)=
      ∫ g,f (act.action g (A.sec i q)) ∂actualUnitPeriodCircleMeasure := by
  rw [book_native_stock_orbit_weighted_line_integral_eq_haar act z α hNorm f hf,
    A.fiber_haar_eq_of_same_base hπ (A.sec i q) z (hz.trans (A.secProject i q hi).symm)]
  exact book_native_stock_fiber_haar_apply_integral act (A.sec i q) f hf

#print axioms book_native_stock_orbit_phase_smooth
#print axioms book_native_stock_orbit_pushforward_shifted_cell
#print axioms book_native_stock_fiber_haar_apply_integral
#print axioms book_native_stock_orbit_weighted_line_integral_eq_haar
#print axioms book_native_stock_fiber_haar_initial_phase
#print axioms BookNativeStockCircleAtlas.fiber_haar_eq_of_same_base
#print axioms BookNativeStockCircleAtlas.fiber_haar_sections_overlap
#print axioms BookNativeStockCircleAtlas.weighted_line_integral_eq_same_base_section
end CannasHarness.Smooth.Ch30NativeChern

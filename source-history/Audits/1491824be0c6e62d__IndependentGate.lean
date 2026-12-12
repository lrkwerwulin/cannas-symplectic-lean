import CannasHarness.Chapter30ActualNativeStockGaugeChoice
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawGaugeChoice
open Ch30BookCircle
universe u
variable {B : Type u} [TopologicalSpace B]

theorem raw_circle_phase_has_true_local_period_one_log (U : Set B) (hU : IsOpen U)
    (q : B→Circle) (hq : ContinuousOn q U) (x : B) (hx : x∈U) :
    ∃ (V : Set B),IsOpen V ∧ x∈V ∧ V⊆U ∧
      ∃ f : B→ℝ,ContinuousOn f V ∧ ∀ y∈V,Circle.exp (2*Real.pi*f y)=q y :=
  book_native_phase_exists_local_log U hU q hq x hx

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]

/-- The literal integral Čech classes are equal under actual
changes of sections and lifts, with no supplied comparison
phase or integral coboundary. -/
theorem raw_actual_lifted_covers_give_same_integral_chern
    (π : P→B) (act : SmoothAction StockCircleModel Circle F P)
    (hFree : ∀ p g h,act.action g p=act.action h p → g=h)
    (C D : BookNativeCechOpenCover B)
    (a : BookCechSmoothCircleLifts (E:=E) C.opens) (b : BookCechSmoothCircleLifts (E:=E) D.opens)
    (v : C.Index→B→P) (w : D.Index→B→P)
    (hProj : ∀ j x,x∈D.opens j → π (w j x)=x)
    (hw : ∀ j,ContinuousOn (w j) (D.opens j))
    (hA : ∀ i j x,x∈C.opens i → x∈C.opens j → v j x=act.action (a.phase i j x) (v i x))
    (hB : ∀ i j x,x∈D.opens i → x∈D.opens j → w j x=act.action (b.phase i j x) (w i x))
    (coord : C.Index→P→Circle)
    (hCoord : ∀ i,ContinuousOn (coord i) (π ⁻¹' C.opens i))
    (hRev : ∀ i p,π p∈C.opens i → act.action (coord i p) (v i (π p))=p) :
    (bookNativeStockChernPresentation C a).cls=(bookNativeStockChernPresentation D b).cls :=
  book_native_stock_covered_chern_independent_of_sections π act hFree C D a b
    v w hProj hw hA hB coord hCoord hRev

#print axioms raw_circle_phase_has_true_local_period_one_log
#print axioms raw_actual_lifted_covers_give_same_integral_chern
end CannasHarness.Smooth.Ch30NativeChern.RawGaugeChoice

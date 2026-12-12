import CannasHarness.Chapter30ActualNativeIntegralCechCoverComparison
import CannasHarness.Chapter30ActualBookCechConnectionDescent

/-! The signed comparison on an actual principal circle
cover with continuous transition lifts. It is a theorem into
the actual ordinary smooth-form quotient, not a name for a
connection form or a compatibility assumption on classes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E F : Type*} {B : Type u} {P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def bookNativeStockChernPresentation
    (W : BookNativeCechOpenCover B) (a : BookCechSmoothCircleLifts (E:=E) W.opens) :
    BookNativeIntegralCechPresentation B where
  cover := W
  cocycle := {
    coeff := a.intDefect
    locallyConstant := a.intDefect_local_constant W.open_opens
    cocycle := a.intDefect_cocycle
  }

def bookNativeStockChernCoveredClass
    (W : BookNativeCechOpenCover B) (a : BookCechSmoothCircleLifts (E:=E) W.opens) :
    BookNativeIntegralCechH2 B :=
  (bookNativeStockChernPresentation W a).cls

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- The original integral lift defect is sent to negative
curvature, with smoothness and closedness derived from the
true connection. Existence of the lifted cover and basic
identity are exact inputs, not quotient assumptions. -/
theorem book_native_stock_covered_chern_comparison
    (W : BookNativeCechOpenCover B) (a : BookCechSmoothCircleLifts (E:=E) W.opens)
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (act : SmoothAction StockCircleModel Circle F P)
    (s : W.Index→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (W.opens i))
    (hRight : ∀ i x,x∈W.opens i → π (s i x)=x)
    (hGauge : ∀ i j x,x∈W.opens i → x∈W.opens j → s j x=act.action (a.phase i j x) (s i x))
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1)
    (β : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    ∃ (hβs : β.IsSmooth) (hβc : β.IsClosed),
      bookNativeIntegralCechComparison (E:=E) (bookNativeStockChernCoveredClass W a)=
        bookNativeNegativeCurvatureClass β hβs hβc := by
  let d := bookNativeCircleConnectionDescent W.open_opens a act s hs hGauge α hInv hNorm
    W.covers π hπ hRight hα β hβ
  exact ⟨d.curvatureSmooth,d.curvatureClosed,
    book_native_integral_cech_cls_as_descent (bookNativeStockChernPresentation W a) d⟩

#print axioms bookNativeStockChernPresentation
#print axioms book_native_stock_covered_chern_comparison
end CannasHarness.Smooth.Ch30NativeChern

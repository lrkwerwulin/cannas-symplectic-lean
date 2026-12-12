import CannasHarness.Chapter30ActualNativeChernAffineClass
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawAffine
open Ch30BookCircle
universe u
variable {E F : Type*} {B : Type u} {P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "H2" => BookNativeOrdinaryH2 (E:=E) (B:=B)

/-- Original stock period, actual section and connection data.
No hypothesis asserting the curvature class or its sign. -/
theorem raw_actual_covered_chern_and_marked_affine
    (W : BookNativeCechOpenCover B) (L : BookCechSmoothCircleLifts (E:=E) W.opens)
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (act : SmoothAction StockCircleModel Circle F P)
    (s : W.Index→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (W.opens i))
    (hRight : ∀ i x,x∈W.opens i → π (s i x)=x)
    (hGauge : ∀ i j x,x∈W.opens i → x∈W.opens j → s j x=act.action (L.phase i j x) (s i x))
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0) 1)=1)
    (A C κ β : Form E B 2)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hC : C.IsSmooth) (hCc : C.IsClosed)
    (t a : ℝ) (ha : a≠0) (h : C=A+t • κ) (hScale : β=a • κ)
    (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    (∃ (hβs : β.IsSmooth) (hβc : β.IsClosed),
      bookNativeIntegralCechComparison (E:=E) (bookNativeStockChernCoveredClass W L)=
        (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ (-bookNativeClosedTwoFromForm β hβs hβc)) ∧
    bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm C hC hCc)=
      bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm A hA hAc)-
        (t/a) • bookNativeIntegralCechComparison (E:=E) (bookNativeStockChernCoveredClass W L) := by
  obtain ⟨hβs,hβc,hcmp⟩ := book_native_stock_covered_chern_comparison W L π hπ act
    s hs hRight hGauge α hα hInv hNorm β hβ
  exact ⟨⟨hβs,hβc,hcmp⟩,book_native_marked_chern_affine_class_of_forms _ A C κ β
    hA hAc hC hCc hβs hβc t a ha h hScale hcmp⟩

#print axioms raw_actual_covered_chern_and_marked_affine
end CannasHarness.Smooth.Ch30NativeChern.RawAffine

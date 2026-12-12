import CannasHarness.Chapter30ActualNativeStockBasicCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawBasicCurvature
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
  [CompactSpace B] [T2Space B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

theorem raw_total_compact_space_from_actual_compact_base
    (A : BookNativeStockCircleAtlas (E:=E) π act) : IsCompact (univ:Set P) :=
  book_native_stock_circle_total_isCompact A

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space P]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- The base curvature, true basic pullback, and actual ordinary
negative Chern representative are all outputs. -/
theorem raw_canonical_circle_chern_has_unique_actual_basic_curvature
    (A : BookNativeStockCircleAtlas (E:=E) π act) (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0) 1)=1) :
    ∃ (β : Form E B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      Form.exteriorDerivative α=Form.pullback π β ∧
      (∀ γ : Form E B 2,Form.exteriorDerivative α=Form.pullback π γ → β=γ) ∧
      bookNativeIntegralCechComparison (E:=E) A.chern=
        (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ (-bookNativeClosedTwoFromForm β hβs hβc) := by
  obtain ⟨β,hs,hc,hBasic,hClass⟩ := book_native_stock_connection_constructs_basic_curvature A α hα hInv hNorm
  exact ⟨β,hs,hc,hBasic,fun γ hγ => book_native_stock_basic_curvature_unique A α hα β γ hBasic hγ,hClass⟩

#print axioms raw_total_compact_space_from_actual_compact_base
#print axioms raw_canonical_circle_chern_has_unique_actual_basic_curvature
end CannasHarness.Smooth.Ch30NativeChern.RawBasicCurvature

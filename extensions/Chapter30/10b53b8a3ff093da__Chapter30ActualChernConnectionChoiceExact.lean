import CannasHarness.Chapter30ActualNativeStockBasicCurvature

/-! The reference connection may be chosen freely on the same actual
stock principal bundle. The ordinary de Rham quotient supplies the
genuine smooth exact difference of the two literal curvatures. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {E F Q P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space P] [T2Space Q] [CompactSpace Q]
  {π : P→Q} {act : SmoothAction StockCircleModel Circle F P}
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- From an actual arbitrary normalized invariant connection on the
original total space, not a curvature chosen up to cohomology. -/
theorem actual_native_stock_connection_choice_exact_curvature
    (PAtlas : BookNativeStockCircleAtlas (E:=E) π act)
    (β₀ : Form E Q 2) (hβ₀s : β₀.IsSmooth) (hβ₀c : β₀.IsClosed)
    (h₀ : bookNativeIntegralCechComparison (E:=E) PAtlas.chern=
      bookNativeNegativeCurvatureClass β₀ hβ₀s hβ₀c)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hI : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hN : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ=>act.action (actualBookCircleExp t) p) 0) 1)=1) :
    ∃ (β : Form E Q 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      Form.exteriorDerivative α=Form.pullback π β ∧
      bookNativeIntegralCechComparison (E:=E) PAtlas.chern=
        bookNativeNegativeCurvatureClass β hβs hβc ∧
      ∃ θ : Form E Q 1,θ.IsSmooth ∧ β-β₀=Form.exteriorDerivative θ := by
  obtain ⟨β,hβs,hβc,hP,hC⟩ := book_native_stock_connection_constructs_basic_curvature PAtlas α hα hI hN
  have hSame : bookNativeNegativeCurvatureClass β₀ hβ₀s hβ₀c=
      bookNativeNegativeCurvatureClass β hβs hβc := h₀.symm.trans hC
  obtain ⟨θ,hθ,hEq⟩ := (book_native_h2_eq_iff
    (-bookNativeClosedTwoFromForm β₀ hβ₀s hβ₀c)
    (-bookNativeClosedTwoFromForm β hβs hβc)).mp hSame
  refine ⟨β,hβs,hβc,hP,hC,θ,hθ,?_⟩
  change -β₀ - -β=Form.exteriorDerivative θ at hEq
  calc
    β-β₀=-β₀ - -β := by abel
    _=_ := hEq

#print axioms actual_native_stock_connection_choice_exact_curvature
end CannasHarness.Smooth.Ch30NativeChern

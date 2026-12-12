import CannasHarness.Chapter30ActualBookCechConnectionDescent
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawCircleGauge
open Ch30BookCircle
variable {E F B P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace E B]
  [TopologicalSpace P] [ChartedSpace F P] {U : ι→Set B}
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_stock_lift_has_no_smoothness_assumption
    (V : Set B) (hV : IsOpen V) (f : B→ℝ) (a : B→Circle)
    (hf : ContinuousOn f V) (ha : ContMDiffOn IB IC ∞ a V)
    (h : ∀ x∈V,Circle.exp (2*Real.pi*f x)=a x) :
    ContMDiffOn IB IR ∞ f V :=
  book_continuous_period_one_lift_smoothOn a f V hV ha hf h

theorem raw_actual_int_defect_no_integer_hypothesis (hU : ∀ i,IsOpen (U i))
    (a : BookCechSmoothCircleLifts (E:=E) U) :
    ∃ n : ι→ι→ι→B→ℤ,
      (∀ i j k x,x∈U i → x∈U j → x∈U k →
        (n i j k x:ℝ)=a.logs j k x-a.logs i k x+a.logs i j x) ∧
      (∀ i j k x,x∈U i → x∈U j → x∈U k → n i j k =ᶠ[𝓝 x] fun _ => n i j k x) ∧
      ∀ i j k l x,x∈U i → x∈U j → x∈U k → x∈U l →
        n j k l x-n i k l x+n i j l x-n i j k x=0 :=
  ⟨a.intDefect,a.intDefect_cast,a.intDefect_local_constant hU,a.intDefect_cocycle⟩

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

theorem raw_actual_connection_descent_no_closedness_hypothesis
    (hU : ∀ i,IsOpen (U i)) (hC : ∀ x,∃ i,x∈U i)
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (a : BookCechSmoothCircleLifts (E:=E) U)
    (act : SmoothAction StockCircleModel Circle F P)
    (s : ι→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (U i))
    (hRight : ∀ i x,x∈U i → π (s i x)=x)
    (hGauge : ∀ i j x,x∈U i → x∈U j → s j x=act.action (a.phase i j x) (s i x))
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1)
    (β : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    ∃ d : BookNativeCechDescent (E:=E) (a.realCocycle hU),
      d.logs=a.logs ∧ d.localForm=(fun i => Form.pullback (s i) α) ∧
      d.curvature=β ∧ β.IsSmooth ∧ β.IsClosed ∧
      ∀ i x,x∈U i → Form.exteriorDerivative (Form.pullback (s i) α) x=β x := by
  let d := bookNativeCircleConnectionDescent hU a act s hs hGauge α hInv hNorm hC π hπ hRight hα β hβ
  exact ⟨d,rfl,rfl,rfl,d.curvatureSmooth,d.curvatureClosed,d.curvatureOnPatch⟩

#print axioms raw_stock_lift_has_no_smoothness_assumption
#print axioms raw_actual_int_defect_no_integer_hypothesis
#print axioms raw_actual_connection_descent_no_closedness_hypothesis
end CannasHarness.Smooth.Ch30NativeChern.RawCircleGauge

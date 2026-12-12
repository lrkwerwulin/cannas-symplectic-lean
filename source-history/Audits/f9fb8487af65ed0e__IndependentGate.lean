import CannasHarness.Chapter30ActualNativeStockCanonicalChern
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawCanonical
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

theorem raw_unlifted_circle_atlas_has_real_lifts (A : BookNativeStockCircleAtlas (E:=E) π act) :
    ∃ (V : BookNativeCechOpenCover B) (r : V.Index→A.cover.Index),
      (∀ i,V.opens i⊆A.cover.opens (r i)) ∧
      ∃ f : V.Index→V.Index→B→ℝ,
      ∀ i j,ContinuousOn (f i j) (V.opens i∩V.opens j) ∧
        ∀ x∈V.opens i∩V.opens j,Circle.exp (2*Real.pi*f i j x)=A.coord (r i) (A.sec (r j) x) := by
  obtain ⟨L⟩ := A.exists_lifted
  refine ⟨L.cover,L.label,L.subordinate,L.lift.logs,?_⟩
  intro i j
  refine ⟨L.lift.logContinuous i j,?_⟩
  intro x hx
  exact (L.lift.lift i j x hx.1 hx.2).trans (congrFun (L.phase_eq i j) x)

variable [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- No cover with prechosen lifts and no comparison between
the two principal atlases is asserted in the input. -/
theorem raw_two_actual_atlases_same_chern_and_negative_curvature
    (A A' : BookNativeStockCircleAtlas (E:=E) π act)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0) 1)=1)
    (β : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    A.chern=A'.chern ∧
    ∃ (hβs : β.IsSmooth) (hβc : β.IsClosed),
      bookNativeIntegralCechComparison (E:=E) A'.chern=
        (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ (-bookNativeClosedTwoFromForm β hβs hβc) := by
  exact ⟨A.chern_eq A',book_native_stock_canonical_chern_eq_negative_curvature A' α hα hInv hNorm β hβ⟩

#print axioms raw_unlifted_circle_atlas_has_real_lifts
#print axioms raw_two_actual_atlases_same_chern_and_negative_curvature
end CannasHarness.Smooth.Ch30NativeChern.RawCanonical

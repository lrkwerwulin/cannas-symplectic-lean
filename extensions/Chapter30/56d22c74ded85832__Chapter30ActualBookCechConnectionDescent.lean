import CannasHarness.Chapter30ActualBookCechSectionCurvature
import CannasHarness.Chapter30ActualBookCechIntegerDefect

/-! The genuine section forms of an invariant period-one
connection furnish the de Rham descent of the actual integral
lift defect on the same original smooth cover. This package
does not yet compare the globally canonical quotient class. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
variable {E F B P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {U : ι→Set B}

theorem book_native_circle_section_form_delta
    (hU : ∀ i,IsOpen (U i))
    (a : BookCechSmoothCircleLifts (E:=E) U) (act : SmoothAction StockCircleModel Circle F P)
    (s : ι→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (U i))
    (hGauge : ∀ i j x,x∈U i → x∈U j → s j x=act.action (a.phase i j x) (s i x))
    (α : Form F P 1)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1) (i j : ι) (x : B) (hi : x∈U i) (hj : x∈U j) :
    Form.pullback (E:=E) (s j) α x-Form.pullback (E:=E) (s i) α x=
      bookNativeCechDifferential (a.logs i j) x := by
  let W := U i∩U j
  have hW : IsOpen W := (hU i).inter (hU j)
  have hfs : ContMDiffAt IB IR ∞ (a.logs i j) x :=
    (a.logsSmooth hU i j).contMDiffAt (hW.mem_nhds ⟨hi,hj⟩)
  have hs' : ContMDiffAt IB IP ∞ (s i) x :=
    (hs i).contMDiffAt ((hU i).mem_nhds hi)
  have hEq : s j =ᶠ[𝓝 x] fun y => act.action (actualBookCircleExp (a.logs i j y)) (s i y) := by
    filter_upwards [hW.mem_nhds ⟨hi,hj⟩] with y hy
    rw [a.lift i j y hy.1 hy.2]
    exact hGauge i j y hy.1 hy.2
  apply book_native_cech_oneForm_ext_of_eval (Form.pullback (E:=E) (s j) α-Form.pullback (E:=E) (s i) α)
    (bookNativeCechDifferential (a.logs i j)) x
  intro v
  rw [book_native_cech_differential_eval _ _ hfs]
  exact book_native_gauge_oneForm_eval act actualBookCircleExp actual_book_circle_exp_smooth
    actual_book_circle_exp_zero actual_book_circle_exp_add α hInv hNorm (s i) (s j)
    (a.logs i j) x (hfs.mdifferentiableAt (by simp)) (hs'.mdifferentiableAt (by simp)) hEq v

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- The exact logarithms, local forms and ordinary two-form are
the original ones, with genuine smoothness and all identities. -/
def bookNativeCircleConnectionDescent
    (hU : ∀ i,IsOpen (U i))
    (a : BookCechSmoothCircleLifts (E:=E) U) (act : SmoothAction StockCircleModel Circle F P)
    (s : ι→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (U i))
    (hGauge : ∀ i j x,x∈U i → x∈U j → s j x=act.action (a.phase i j x) (s i x))
    (α : Form F P 1)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1)
    (hCover : ∀ x,∃ i,x∈U i) (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (hRight : ∀ i y,y∈U i → π (s i y)=y)
    (hα : α.IsSmooth) (β : Form E B 2) (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    BookNativeCechDescent (E:=E) (a.realCocycle hU) := by
  have hB := book_native_section_curvature_smooth_closed π hπ U hU hCover s hs hRight α hα β hβ
  exact {
    logs := a.logs
    logsSmooth := a.logsSmooth hU
    logsDelta := fun i j k x hi hj hk => (a.intDefect_cast i j k x hi hj hk).symm
    localForm := fun i => Form.pullback (s i) α
    localSmooth := fun i => book_native_pullback_smooth_on_open α hα _ (U i) (hU i) (hs i)
    localDelta := book_native_circle_section_form_delta hU a act s hs hGauge α hInv hNorm
    curvature := β
    curvatureSmooth := hB.1
    curvatureClosed := hB.2
    curvatureOnPatch := fun i x hx => book_native_section_curvature_at π hπ _ (hU i) _ (hs i)
      (hRight i) α hα β hβ x hx
  }

#print axioms book_native_circle_section_form_delta
#print axioms bookNativeCircleConnectionDescent
end CannasHarness.Smooth.Ch30NativeChern

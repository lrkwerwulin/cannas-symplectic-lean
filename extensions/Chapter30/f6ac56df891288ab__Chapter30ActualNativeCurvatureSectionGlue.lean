import CannasHarness.Chapter30ActualNativeStockCanonicalChern

/-! The actual exterior derivatives of the section forms of
an invariant period-one connection glue to a genuine smooth
closed ordinary 2-form, without a basic-curvature witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [FiniteDimensional ℝ E] [CompactSpace B] [T2Space B]
  [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]
  {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem book_native_actual_connection_section_curvature
    {A : BookNativeStockCircleAtlas (E:=E) π act} (L : BookNativeStockLiftedAtlas A)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInv : ∀ g p (v : F),Form.eval₁ α (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ α p v)
    (hNorm : ∀ p : P,Form.eval₁ α p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (actualBookCircleExp t) p) 0) 1)=1) :
    ∃ β : Form E B 2,β.IsSmooth ∧ β.IsClosed ∧
      ∀ i x,x∈L.cover.opens i → Form.exteriorDerivative (Form.pullback (L.sections i) α) x=β x := by
  let U := L.cover.opens
  let η (i : L.cover.Index) : Form E B 1 := Form.pullback (L.sections i) α
  have hU (i : L.cover.Index) : IsOpen (U i) := L.cover.open_opens i
  have hη (i : L.cover.Index) : (η i).IsSmoothOn (U i) :=
    book_native_pullback_smooth_on_open α hα _ _ (hU i) (L.sections_smooth i)
  have hηδ (i j : L.cover.Index) (x : B) (hi : x∈U i) (hj : x∈U j) :
      η j x-η i x=bookNativeCechDifferential (L.lift.logs i j) x :=
    book_native_circle_section_form_delta hU L.lift act L.sections L.sections_smooth
      L.sections_gauge α hInv hNorm i j x hi hj
  have hd (i j : L.cover.Index) :
      EqOn (bookNativeFormView (Form.exteriorDerivative (η i)))
        (bookNativeFormView (Form.exteriorDerivative (η j))) (U i∩U j) := by
    intro x hx
    let W := U i∩U j
    have ho : IsOpen W := (hU i).inter (hU j)
    have he : EqOn (bookNativeFormView (η j-η i))
        (bookNativeFormView (bookNativeCechDifferential (L.lift.logs i j))) W :=
      fun x hx => hηδ i j x hx.1 hx.2
    have hh := book_native_cech_patch_exterior_congr_at _ _ W ho he x hx
    rw [book_native_cech_patch_exterior_sub _ _ W ho
      (book_native_cech_form_smoothOn_mono _ (hη j) inter_subset_right)
      (book_native_cech_form_smoothOn_mono _ (hη i) inter_subset_left) x hx,
      book_native_cech_exterior_differential_zero W ho _ (L.lift.logsSmooth hU i j) x hx] at hh
    exact (sub_eq_zero.mp hh).symm
  obtain ⟨β,hβ,hβe⟩ := book_native_cech_glue_smooth_open_cover U hU L.cover.covers
    (fun i => Form.exteriorDerivative (η i))
    (fun i => book_native_cech_patch_exterior_smoothOn _ (hU i) _ (hη i)) hd
  have hb0 (x : B) : Form.exteriorDerivative β x=0 := by
    obtain ⟨i,hi⟩ := L.cover.covers x
    exact (book_native_cech_patch_exterior_congr_at β _ _ (hU i) (hβe i) x hi).trans
      (book_native_cech_patch_exterior_exterior_zero _ _ (hU i) (hη i) x hi)
  exact ⟨β,hβ,book_native_cech_closed_of_exterior_zero β hβ hb0,fun i x hx => (hβe i hx).symm⟩

#print axioms book_native_actual_connection_section_curvature
end CannasHarness.Smooth.Ch30NativeChern

import CannasHarness.Chapter30ActualBookCechGauge
import CannasHarness.Chapter30ActualCechWeightedDescent

/-! The exterior curvature on actual local right inverses,
with no extension or smoothness assumption beyond the true
open patch. Its global closedness follows from the same
actual cover and the genuine local d²=0. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
variable {E F B P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)

theorem book_native_section_curvature_at
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (W : Set B) (hW : IsOpen W) (s : B→P) (hs : ContMDiffOn IB IP ∞ s W)
    (hRight : ∀ y∈W,π (s y)=y)
    (α : Form F P 1) (hα : α.IsSmooth) (β : Form E B 2)
    (hβ : Form.exteriorDerivative α=Form.pullback π β) (x : B) (hx : x∈W) :
    Form.exteriorDerivative (Form.pullback s α) x=β x := by
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen s hW hs α hα x hx,hβ]
  have hBase : π ∘ s =ᶠ[𝓝 x] id := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact hRight y hy
  let D : E→L[ℝ]F := mfderiv IB IP s x
  let L : F→L[ℝ]E := mfderiv IP IB π (s x)
  have hJet : L.comp D=ContinuousLinearMap.id ℝ E := by
    have hComp := mfderiv_comp x (hπ.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [hBase.mfderiv_eq (I:=IB) (I':=IB),mfderiv_id] at hComp
    exact hComp.symm
  apply ContinuousAlternatingMap.ext
  intro v
  change (show E [⋀^Fin 2]→L[ℝ]ℝ from β (π (s x))) (fun i => L (D (v i)))=β x v
  have hV : (fun i => L (D (v i)))=v := by
    funext i
    exact DFunLike.congr_fun hJet (v i)
  rw [hRight x hx,hV]
  rfl

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

/-- Closedness is a consequence, not an extra condition on
the curvature witness. Smoothness may be derived on the same
cover if not already part of the given basic descent. -/
theorem book_native_section_curvature_smooth_closed
    (π : P→B) (hπ : ContMDiff IP IB ∞ π)
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i)
    (s : ι→B→P) (hs : ∀ i,ContMDiffOn IB IP ∞ (s i) (U i))
    (hRight : ∀ i y,y∈U i → π (s i y)=y)
    (α : Form F P 1) (hα : α.IsSmooth) (β : Form E B 2)
    (hβ : Form.exteriorDerivative α=Form.pullback π β) :
    β.IsSmooth ∧ β.IsClosed := by
  let A (i : ι) := (Form.pullback (E:=E) (s i) α : Form E B 1)
  have hA (i : ι) : (A i).IsSmoothOn (U i) :=
    book_native_pullback_smooth_on_open α hα (s i) (U i) (hU i) (hs i)
  have hE (i : ι) : EqOn (bookNativeFormView β)
      (bookNativeFormView (Form.exteriorDerivative (A i))) (U i) :=
    fun y hy => (book_native_section_curvature_at π hπ _ (hU i) _ (hs i)
      (hRight i) α hα β hβ y hy).symm
  have hSmooth : β.IsSmooth := (book_native_cech_smoothOn_univ β).mp (by
    apply book_native_cech_smoothOn_from_local_germs
    intro x _
    obtain ⟨i,hi⟩ := hCover x
    obtain ⟨Γ,hΓ,hG⟩ := book_native_cech_patch_form_global_germ _ (hU i) _
      (book_native_cech_patch_exterior_smoothOn _ (hU i) _ (hA i)) x hi
    exact ⟨Γ,hΓ,(Filter.eventuallyEq_of_mem ((hU i).mem_nhds hi) (hE i)).trans hG⟩)
  refine ⟨hSmooth,book_native_cech_closed_of_exterior_zero β hSmooth ?_⟩
  intro x
  obtain ⟨i,hi⟩ := hCover x
  exact (book_native_cech_patch_exterior_congr_at β _ _ (hU i) (hE i) x hi).trans
    (book_native_cech_patch_exterior_exterior_zero _ _ (hU i) (hA i) x hi)

#print axioms book_native_section_curvature_at
#print axioms book_native_section_curvature_smooth_closed
end CannasHarness.Smooth.Ch30NativeChern

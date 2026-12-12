import CannasHarness.Chapter30ActualCechWeightedDescent

/-! Choice independence at the level of actual native forms.
For two descents on the same smooth cover the signed curvature
difference is the exterior derivative of an actual global
smooth 1-form. No global cohomology objects are required here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι→Set B}
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable [T2Space B] [CompactSpace B]

/-- Two genuine descents of the same cocycle have curvatures
differing by the derivative of a genuine smooth global form. -/
theorem book_native_cech_descent_exact_difference
    (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    {n : BookNativeCechRealTwo U} (a b : BookNativeCechDescent (E:=E) n) :
    ∃ θ : Form E B 1,θ.IsSmooth ∧ b.curvature-a.curvature=Form.exteriorDerivative θ := by
  obtain ⟨w⟩ := exists_book_native_cech_smooth_weights (E:=E) U hU hCov
  let g : ι→ι→B→ℝ := fun i j => b.logs i j-a.logs i j
  have hgSmooth (i j : ι) : ContMDiffOn IB IR ∞ (g i j) (U i∩U j) :=
    (b.logsSmooth i j).sub (a.logsSmooth i j)
  let c := bookCechWeightOne w.toBookFiniteCechWeights g
  have hc (i : ι) : ContMDiffOn IB IR ∞ (c i) (U i) := book_native_cech_weight_one_smoothOn w hU g hgSmooth i
  have hδ (i j : ι) (x : B) (hi : x∈U i) (hj : x∈U j) :
      c j x-c i x=g i j x :=
    book_cech_weighted_difference_of_lifts w.toBookFiniteCechWeights b.logs a.logs n.coeff
      b.logsDelta a.logsDelta i j x hi hj
  let θ (i : ι) : Form E B 1 := (b.localForm i-a.localForm i)-bookNativeCechDifferential (c i)
  have hθ (i : ι) : (θ i).IsSmoothOn (U i) :=
    book_native_cech_form_sub_smoothOn _ _ (U i)
      (book_native_cech_form_sub_smoothOn _ _ (U i) (b.localSmooth i) (a.localSmooth i))
      (book_native_cech_differential_smoothOn _ (hU i) _ (hc i))
  have hEq (i j : ι) : EqOn (bookNativeFormView (θ i)) (bookNativeFormView (θ j)) (U i∩U j) := by
    intro x hx
    let W := U i∩U j
    have hW : IsOpen W := (hU i).inter (hU j)
    have hci : ContMDiffOn IB IR ∞ (c i) W := (hc i).mono inter_subset_left
    have hcj : ContMDiffOn IB IR ∞ (c j) W := (hc j).mono inter_subset_right
    have hEqg : EqOn (c j-c i) (g i j) W :=
      fun y hy => hδ i j y hy.1 hy.2
    have hdg := book_native_cech_differential_congr_at (E:=E) _ _ W hW hEqg x hx
    rw [book_native_cech_differential_sub_at (E:=E) _ _ W hW hcj hci x hx] at hdg
    have hDiff : bookNativeCechDifferential (E:=E) (g i j) x=
        bookNativeCechDifferential (b.logs i j) x-bookNativeCechDifferential (a.logs i j) x :=
      book_native_cech_differential_sub_at _ _ W hW (b.logsSmooth i j) (a.logsSmooth i j) x hx
    have hz : θ j x-θ i x=0 := by
      change (b.localForm j x-a.localForm j x-bookNativeCechDifferential (c j) x)-
        (b.localForm i x-a.localForm i x-bookNativeCechDifferential (c i) x)=0
      calc
        _ = (b.localForm j x-b.localForm i x)-(a.localForm j x-a.localForm i x)-
          (bookNativeCechDifferential (c j) x-bookNativeCechDifferential (c i) x) := by abel
        _ = 0 := by
          rw [b.localDelta i j x hx.1 hx.2,a.localDelta i j x hx.1 hx.2,hdg,hDiff,sub_self]
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨Θ,hΘ,hΘe⟩ := book_native_cech_glue_smooth_open_cover U hU hCov θ hθ hEq
  refine ⟨Θ,hΘ,?_⟩
  funext x
  obtain ⟨i,hi⟩ := hCov x
  change b.curvature x-a.curvature x=Form.exteriorDerivative Θ x
  rw [book_native_cech_patch_exterior_congr_at Θ _ (U i) (hU i) (hΘe i) x hi]
  change _=Form.exteriorDerivative ((b.localForm i-a.localForm i)-bookNativeCechDifferential (c i)) x
  rw [book_native_cech_patch_exterior_sub _ _ (U i) (hU i)
    (book_native_cech_form_sub_smoothOn _ _ (U i) (b.localSmooth i) (a.localSmooth i))
    (book_native_cech_differential_smoothOn _ (hU i) _ (hc i)) x hi,
    book_native_cech_patch_exterior_sub _ _ (U i) (hU i) (b.localSmooth i) (a.localSmooth i) x hi,
    book_native_cech_exterior_differential_zero (U i) (hU i) _ (hc i) x hi,sub_zero,
    b.curvatureOnPatch i x hi,a.curvatureOnPatch i x hi]

#print axioms book_native_cech_descent_exact_difference
end CannasHarness.Smooth.Ch30NativeChern

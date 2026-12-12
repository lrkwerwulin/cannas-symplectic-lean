import CannasHarness.Chapter30ActualCechWeightedDescent
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawLocal
variable {B E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]

theorem raw_native_subtraction_all_degrees {k : ℕ} (A C : Form E B k)
    (U : Set B) (hU : IsOpen U) (hA : A.IsSmoothOn U) (hC : C.IsSmoothOn U)
    (x : B) (hx : x∈U) :
    Form.exteriorDerivative (A-C) x=Form.exteriorDerivative A x-Form.exteriorDerivative C x :=
  book_native_cech_patch_exterior_sub A C U hU hA hC x hx

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]
theorem raw_actual_second_derivative (f : B→ℝ) (U : Set B) (hU : IsOpen U)
    (h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f U) (x : B) (hx : x∈U) :
    Form.exteriorDerivative (bookNativeCechDifferential (E:=E) f) x=0 :=
  book_native_cech_exterior_differential_zero U hU f h x hx

/-- Genuine weighted native global curvature without a supplied
real logarithm lift, local primitives, or closed curvature. -/
theorem raw_actual_native_weighted_curvature
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    (n : BookNativeCechRealTwo U) :
    ∃ (g : ι→ι→B→ℝ) (η : ι→Form E B 1) (F : Form E B 2),
      (∀ i j,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (g i j) (U i∩U j)) ∧
      (∀ i j k x,x∈U i → x∈U j → x∈U k →
        g j k x-g i k x+g i j x=n.coeff i j k x) ∧
      (∀ i,(η i).IsSmoothOn (U i)) ∧
      (∀ i j x,x∈U i → x∈U j → η j x-η i x=bookNativeCechDifferential (g i j) x) ∧
      F.IsSmooth ∧ F.IsClosed ∧
      ∀ i x,x∈U i → Form.exteriorDerivative (η i) x=F x := by
  obtain ⟨d⟩ := exists_book_native_cech_descent (E:=E) U hU hCov n
  exact ⟨d.logs,d.localForm,d.curvature,d.logsSmooth,d.logsDelta,d.localSmooth,
    d.localDelta,d.curvatureSmooth,d.curvatureClosed,d.curvatureOnPatch⟩
#print axioms raw_native_subtraction_all_degrees
#print axioms raw_actual_second_derivative
#print axioms raw_actual_native_weighted_curvature
end CannasHarness.Smooth.Ch30NativeChern.RawLocal

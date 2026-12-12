import CannasHarness.Chapter30ActualNativeIntegralCechCoverComparison
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawOrdinary
universe u
variable {E : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
local notation "H2" => BookNativeOrdinaryH2 (E:=E) (B:=B)

theorem raw_actual_smooth_form_quotient (A C : bookNativeClosedTwo (E:=E) (B:=B)) :
    ((LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ A : H2)=
      (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ C ↔
      ∃ θ : Form E B 1,θ.IsSmooth ∧ A.1.1-C.1.1=Form.exteriorDerivative θ :=
  book_native_h2_eq_iff A C

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

/-- The map evaluates to minus the literal curvature, not an
axiomatized class or the positive-sign convention. -/
theorem raw_integral_eval_actual_negative_curvature
    (p : BookNativeIntegralCechPresentation B)
    (d : BookNativeCechDescent (E:=E) p.cocycle.toReal) :
    bookNativeIntegralCechComparison (E:=E) p.cls=
      (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ
        (-bookNativeClosedTwoFromForm d.curvature d.curvatureSmooth d.curvatureClosed) :=
  book_native_integral_cech_cls_as_descent p d

theorem raw_integral_refinement_preserves_actual_class
    (a b : BookNativeIntegralCechPresentation B) (h : a.Rel b) :
    a.cls=b.cls ∧
      bookNativeIntegralCechComparison (E:=E) a.cls=bookNativeIntegralCechComparison (E:=E) b.cls := by
  have hh : a.cls=b.cls := Quot.sound h
  exact ⟨hh,congrArg (bookNativeIntegralCechComparison (E:=E)) hh⟩

theorem raw_integral_sum_actual_class
    (U : BookNativeCechOpenCover B) (a b : BookNativeIntegralCechTwo U.opens) :
    bookNativeIntegralCechComparison (E:=E) (BookNativeIntegralCechPresentation.cls ⟨U,a.add b⟩)=
      bookNativeIntegralCechComparison (E:=E) (BookNativeIntegralCechPresentation.cls ⟨U,a⟩)+
      bookNativeIntegralCechComparison (E:=E) (BookNativeIntegralCechPresentation.cls ⟨U,b⟩) :=
  book_native_integral_cech_same_cover_add U a b

#print axioms raw_actual_smooth_form_quotient
#print axioms raw_integral_eval_actual_negative_curvature
#print axioms raw_integral_refinement_preserves_actual_class
#print axioms raw_integral_sum_actual_class
end CannasHarness.Smooth.Ch30NativeChern.RawOrdinary

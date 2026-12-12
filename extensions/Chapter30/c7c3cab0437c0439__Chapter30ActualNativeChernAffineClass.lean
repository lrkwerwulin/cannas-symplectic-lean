import CannasHarness.Chapter30ActualNativeCircleChernComparison

/-! Exact signed affine-class consequences in the actual
ordinary real de Rham quotient. The genuine affine form
identity is input; no claim of constructing the proper moment
map family or of comparison with the old legacy quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
universe u
variable {E : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
local notation "H2" => BookNativeOrdinaryH2 (E:=E) (B:=B)

theorem book_native_negative_curvature_class_neg
    (A : Form E B 2) (hA : A.IsSmooth) (hc : A.IsClosed) :
    bookNativeNegativeCurvatureClass A hA hc =
      -bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm A hA hc) := by
  exact map_neg (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ _

theorem book_native_ordinary_class_of_affine_forms (A C β : Form E B 2)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hC : C.IsSmooth) (hCc : C.IsClosed)
    (hβ : β.IsSmooth) (hβc : β.IsClosed) (t : ℝ) (h : C=A+t • β) :
    bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm C hC hCc)=
      bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm A hA hAc)+
        t • bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm β hβ hβc) := by
  let q := (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ
  let c := bookNativeClosedTwoFromForm C hC hCc
  let a := bookNativeClosedTwoFromForm A hA hAc
  let b := bookNativeClosedTwoFromForm β hβ hβc
  have hc : c=a+t • b := by
    apply Subtype.ext
    apply Subtype.ext
    exact h
  change (q c:H2)=q a+t • q b
  rw [hc,map_add,map_smul]

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

theorem book_native_chern_affine_class_of_forms
    (p : BookNativeIntegralCechH2 B) (A C β : Form E B 2)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hC : C.IsSmooth) (hCc : C.IsClosed)
    (hβ : β.IsSmooth) (hβc : β.IsClosed) (t : ℝ) (h : C=A+t • β)
    (hc : bookNativeIntegralCechComparison (E:=E) p=bookNativeNegativeCurvatureClass β hβ hβc) :
    bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm C hC hCc)=
      bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm A hA hAc)-
        t • bookNativeIntegralCechComparison (E:=E) p := by
  rw [hc,book_native_negative_curvature_class_neg,smul_neg,sub_neg_eq_add]
  exact book_native_ordinary_class_of_affine_forms A C β hA hAc hC hCc hβ hβc t h

theorem book_native_marked_chern_affine_class_of_forms
    (p : BookNativeIntegralCechH2 B) (A C κ β : Form E B 2)
    (hA : A.IsSmooth) (hAc : A.IsClosed) (hC : C.IsSmooth) (hCc : C.IsClosed)
    (hβ : β.IsSmooth) (hβc : β.IsClosed) (t a : ℝ) (ha : a≠0)
    (h : C=A+t • κ) (hScale : β=a • κ)
    (hc : bookNativeIntegralCechComparison (E:=E) p=bookNativeNegativeCurvatureClass β hβ hβc) :
    bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm C hC hCc)=
      bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm A hA hAc)-
        (t/a) • bookNativeIntegralCechComparison (E:=E) p := by
  apply book_native_chern_affine_class_of_forms p A C β hA hAc hC hCc hβ hβc (t/a) _ hc
  rw [h,hScale,smul_smul,div_mul_cancel₀ _ ha]

#print axioms book_native_negative_curvature_class_neg
#print axioms book_native_ordinary_class_of_affine_forms
#print axioms book_native_chern_affine_class_of_forms
#print axioms book_native_marked_chern_affine_class_of_forms
end CannasHarness.Smooth.Ch30NativeChern

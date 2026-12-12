import CannasHarness.Chapter30ActualNativeOrdinaryDeRhamTwo

/-! Negative curvature descends to the actual ordinary real
de Rham quotient, independent of all descent choices and
respected by refinement, actual locally constant shifts,
and addition on the same cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
variable {E B ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι→Set B} {V : κ→Set B}
local notation "H2" => BookNativeOrdinaryH2 (E:=E) (B:=B)

def bookNativeNegativeCurvatureClass (A : Form E B 2) (hA : A.IsSmooth) (hC : A.IsClosed) : H2 :=
  bookNativeOrdinaryH2Class (-bookNativeClosedTwoFromForm A hA hC)

theorem book_native_negative_curvature_class_eq_of_exact
    (F G : Form E B 2) (hF : F.IsSmooth) (hFc : F.IsClosed) (hG : G.IsSmooth) (hGc : G.IsClosed)
    (θ : Form E B 1) (hθ : θ.IsSmooth) (h : G-F=Form.exteriorDerivative θ) :
    bookNativeNegativeCurvatureClass F hF hFc=bookNativeNegativeCurvatureClass G hG hGc := by
  apply (book_native_h2_eq_iff _ _).mpr
  refine ⟨θ,hθ,?_⟩
  change (-F)-(-G)=Form.exteriorDerivative θ
  calc
    _ = G-F := by abel
    _ = _ := h

variable [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B]

def BookNativeCechDescent.ordinaryH2Class {n : BookNativeCechRealTwo U}
    (d : BookNativeCechDescent (E:=E) n) : H2 :=
  bookNativeNegativeCurvatureClass d.curvature d.curvatureSmooth d.curvatureClosed

theorem book_native_cech_descent_ordinary_h2_eq
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i)
    {n : BookNativeCechRealTwo U} (d e : BookNativeCechDescent (E:=E) n) :
    d.ordinaryH2Class=e.ordinaryH2Class := by
  obtain ⟨θ,hθ,he⟩ := book_native_cech_descent_exact_difference hU hCover d e
  exact book_native_negative_curvature_class_eq_of_exact d.curvature e.curvature
    d.curvatureSmooth d.curvatureClosed e.curvatureSmooth e.curvatureClosed θ hθ he

def bookNativeCechCoverOrdinaryClass
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i) (n : BookNativeCechRealTwo U) : H2 :=
  (Classical.choice (exists_book_native_cech_descent (E:=E) U hU hCover n)).ordinaryH2Class

theorem book_native_cech_cover_ordinary_class_eq
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i)
    {n : BookNativeCechRealTwo U} (d : BookNativeCechDescent (E:=E) n) :
    bookNativeCechCoverOrdinaryClass (E:=E) hU hCover n=d.ordinaryH2Class :=
  book_native_cech_descent_ordinary_h2_eq hU hCover _ d

theorem book_native_cech_cover_ordinary_class_refine
    (hU : ∀ i,IsOpen (U i)) (hCoverU : ∀ x,∃ i,x∈U i)
    (hV : ∀ j,IsOpen (V j)) (hCoverV : ∀ x,∃ j,x∈V j)
    (n : BookNativeCechRealTwo U) (r : κ→ι) (h : ∀ j,V j⊆U (r j)) :
    bookNativeCechCoverOrdinaryClass (E:=E) hU hCoverU n=
      bookNativeCechCoverOrdinaryClass (E:=E) hV hCoverV (n.refineCover r h) := by
  let d := Classical.choice (exists_book_native_cech_descent (E:=E) U hU hCoverU n)
  exact (book_native_cech_cover_ordinary_class_eq hU hCoverU d).trans
    ((book_native_cech_cover_ordinary_class_eq hV hCoverV (d.refineCover r h)).symm)

theorem book_native_cech_cover_ordinary_class_coboundary
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i)
    (n m : BookNativeCechRealTwo U) (b : ι→ι→B→ℝ)
    (hb : ∀ i j x,x∈U i → x∈U j → b i j =ᶠ[𝓝 x] fun _ => b i j x)
    (hδ : ∀ i j k x,x∈U i → x∈U j → x∈U k →
      m.coeff i j k x-n.coeff i j k x=bookCechDeltaOne b i j k x) :
    bookNativeCechCoverOrdinaryClass (E:=E) hU hCover n=
      bookNativeCechCoverOrdinaryClass (E:=E) hU hCover m := by
  let d := Classical.choice (exists_book_native_cech_descent (E:=E) U hU hCover n)
  exact (book_native_cech_cover_ordinary_class_eq hU hCover d).trans
    ((book_native_cech_cover_ordinary_class_eq hU hCover (d.changeLocallyConstant hU b hb hδ)).symm)

theorem book_native_cech_cover_ordinary_class_add
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i)
    (n m : BookNativeCechRealTwo U) :
    bookNativeCechCoverOrdinaryClass (E:=E) hU hCover (n.add m)=
      bookNativeCechCoverOrdinaryClass (E:=E) hU hCover n+
        bookNativeCechCoverOrdinaryClass (E:=E) hU hCover m := by
  let a := Classical.choice (exists_book_native_cech_descent (E:=E) U hU hCover n)
  let b := Classical.choice (exists_book_native_cech_descent (E:=E) U hU hCover m)
  rw [book_native_cech_cover_ordinary_class_eq hU hCover (a.add hU b),
    book_native_cech_cover_ordinary_class_eq hU hCover a,
    book_native_cech_cover_ordinary_class_eq hU hCover b]
  unfold BookNativeCechDescent.ordinaryH2Class bookNativeNegativeCurvatureClass bookNativeOrdinaryH2Class
  rw [← map_add]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  change -(a.curvature+b.curvature)= -a.curvature + -b.curvature
  abel

#print axioms book_native_negative_curvature_class_eq_of_exact
#print axioms book_native_cech_descent_ordinary_h2_eq
#print axioms book_native_cech_cover_ordinary_class_refine
#print axioms book_native_cech_cover_ordinary_class_coboundary
#print axioms book_native_cech_cover_ordinary_class_add
end CannasHarness.Smooth.Ch30NativeChern

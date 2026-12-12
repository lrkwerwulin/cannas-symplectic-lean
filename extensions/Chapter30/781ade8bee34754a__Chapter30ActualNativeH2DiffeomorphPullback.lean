import CannasHarness.Chapter30ActualNativeCoincidentLevelReduction
import CannasHarness.Chapter30ActualNativeOrdinaryDeRhamTwo

/-! Actual functoriality on the comparison's existing ordinary
de Rham H²: real pullbacks of smooth forms, exact naturality, and
quotient lifts. No ad hoc map on named characteristic classes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {H L B Q : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
local notation "IB" => 𝓘(ℝ,H)
local notation "IQ" => 𝓘(ℝ,L)
local notation "SB" => bookNativeSmoothForms (E:=H) (B:=B)
local notation "SQ" => bookNativeSmoothForms (E:=L) (B:=Q)
local notation "CB" => bookNativeClosedTwo (E:=H) (B:=B)
local notation "CQ" => bookNativeClosedTwo (E:=L) (B:=Q)
local notation "EB" => LinearMap.range (bookNativeExactTwo (E:=H) (B:=B))
local notation "EQ" => LinearMap.range (bookNativeExactTwo (E:=L) (B:=Q))
local notation "HB" => BookNativeOrdinaryH2 (E:=H) (B:=B)
local notation "HQ" => BookNativeOrdinaryH2 (E:=L) (B:=Q)

/-- Literal smooth pullback on the actual submodule of smooth forms. -/
def bookNativeSmoothFormPullback (f : B→Q) (hf : ContMDiff IB IQ ∞ f) (k : ℕ) :
    SQ k →ₗ[ℝ] SB k where
  toFun A := ⟨Form.pullback f A.1,(book_native_cech_smoothOn_univ _).mp
    (book_native_pullback_smooth_on_open A.1 A.2 f univ isOpen_univ hf.contMDiffOn)⟩
  map_add' A C := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  map_smul' a A := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

theorem book_native_smooth_pullback_exterior (f : B→Q) (hf : ContMDiff IB IQ ∞ f)
    (k : ℕ) (A : SQ k) :
    bookNativeSmoothFormPullback f hf (k+1) (bookNativeSmoothExterior k A)=
      bookNativeSmoothExterior k (bookNativeSmoothFormPullback f hf k A) := by
  apply Subtype.ext
  funext x
  exact (Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen f isOpen_univ
    hf.contMDiffOn A.1 A.2 x (mem_univ x)).symm

/-- Closed forms pull back into the kernel of the actual smooth d. -/
def bookNativeClosedTwoPullback (f : B→Q) (hf : ContMDiff IB IQ ∞ f) :
    CQ →ₗ[ℝ] CB where
  toFun A := ⟨bookNativeSmoothFormPullback f hf 2 A.1,by
    change bookNativeSmoothExterior (E:=H) (B:=B) 2 (bookNativeSmoothFormPullback f hf 2 A.1)=0
    have hZero : bookNativeSmoothExterior (E:=L) (B:=Q) 2 A.1=0 := A.2
    exact (book_native_smooth_pullback_exterior f hf 2 A.1).symm.trans
      ((congrArg (bookNativeSmoothFormPullback f hf 3) hZero).trans (map_zero _))⟩
  map_add' A C := Subtype.ext ((bookNativeSmoothFormPullback f hf 2).map_add A.1 C.1)
  map_smul' a A := Subtype.ext ((bookNativeSmoothFormPullback f hf 2).map_smul a A.1)

/-- Actual smooth representatives and their actual exact primitives
give a canonical pullback on ordinary degree-two cohomology. -/
def bookNativeOrdinaryH2Pullback (f : B→Q) (hf : ContMDiff IB IQ ∞ f) : HQ →ₗ[ℝ] HB :=
  Submodule.mapQ EQ EB (bookNativeClosedTwoPullback f hf) (by
    intro A hA
    obtain ⟨θ,rfl⟩ := hA
    refine ⟨bookNativeSmoothFormPullback f hf 1 θ,?_⟩
    apply Subtype.ext
    exact (book_native_smooth_pullback_exterior f hf 1 θ).symm)

theorem book_native_h2_pullback_rep (f : B→Q) (hf : ContMDiff IB IQ ∞ f) (A : CQ) :
    bookNativeOrdinaryH2Pullback f hf (bookNativeOrdinaryH2Class A)=
      bookNativeOrdinaryH2Class (bookNativeClosedTwoPullback f hf A) := rfl

/-- A literal equality of pulled back smooth forms yields the
corresponding equality on their actual ordinary cohomology classes. -/
theorem book_native_h2_pullback_form (f : B→Q) (hf : ContMDiff IB IQ ∞ f)
    (A : CQ) (C : CB) (h : (Form.pullback f A.1.1 : Form H B 2)=C.1.1) :
    bookNativeOrdinaryH2Pullback f hf (bookNativeOrdinaryH2Class A)=
      bookNativeOrdinaryH2Class C := by
  rw [book_native_h2_pullback_rep]
  apply congrArg bookNativeOrdinaryH2Class
  apply Subtype.ext
  apply Subtype.ext
  exact h

variable [FiniteDimensional ℝ L]

theorem book_native_h2_diffeomorph_pullback_inverse (f : Diffeomorph IB IQ B Q ∞) (A : HQ) :
    bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff (bookNativeOrdinaryH2Pullback f f.contMDiff A)=A := by
  obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective EQ A
  change bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff
    (bookNativeOrdinaryH2Pullback f f.contMDiff (bookNativeOrdinaryH2Class C))=
    bookNativeOrdinaryH2Class C
  rw [book_native_h2_pullback_rep]
  apply book_native_h2_pullback_form
  change (Form.pullback f.symm (Form.pullback f C.1.1 : Form H B 2) : Form L Q 2)=C.1.1
  rw [←book_native_pullback_comp_exact f.symm f f.symm.contMDiff f.contMDiff,
    show (f : B→Q) ∘ f.symm=id from funext f.apply_symm_apply,book_native_pullback_id_exact]

/-- Genuine contravariant cohomology isomorphism of an actual native
quotient diffeomorphism, with the original inverse inducing the inverse. -/
def bookNativeOrdinaryH2Diffeomorph (f : Diffeomorph IB IQ B Q ∞) : HQ ≃ₗ[ℝ] HB :=
  { bookNativeOrdinaryH2Pullback f f.contMDiff with
    invFun := bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff
    left_inv := book_native_h2_diffeomorph_pullback_inverse f
    right_inv := book_native_h2_diffeomorph_pullback_inverse f.symm }

theorem book_native_h2_diffeomorph_pullback_form (f : Diffeomorph IB IQ B Q ∞)
    (A : CQ) (C : CB) (h : (Form.pullback f A.1.1 : Form H B 2)=C.1.1) :
    bookNativeOrdinaryH2Diffeomorph f (bookNativeOrdinaryH2Class A)=
      bookNativeOrdinaryH2Class C :=
  book_native_h2_pullback_form f f.contMDiff A C h

#print axioms bookNativeSmoothFormPullback
#print axioms book_native_smooth_pullback_exterior
#print axioms bookNativeClosedTwoPullback
#print axioms bookNativeOrdinaryH2Pullback
#print axioms book_native_h2_pullback_form
#print axioms book_native_h2_diffeomorph_pullback_inverse
#print axioms bookNativeOrdinaryH2Diffeomorph
#print axioms book_native_h2_diffeomorph_pullback_form
end CannasHarness.Smooth.Ch30NativeChern

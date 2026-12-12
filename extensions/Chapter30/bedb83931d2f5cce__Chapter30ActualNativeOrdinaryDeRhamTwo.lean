import CannasHarness.Chapter30ActualCechNativeRefinement
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The actual ordinary degree-two de Rham space:
ker of exterior derivative on smooth 2-forms divided by its
range from smooth 1-forms, not a name for a stipulated class.
Compatibility with the legacy project interface is separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)

theorem book_native_form_exterior_smul {k : ℕ} (a : ℝ) (A : Form E B k) :
    Form.exteriorDerivative (a • A)=a • Form.exteriorDerivative A := by
  funext p
  let c := chartAt E p
  let y := c p
  let L : E→L[ℝ]E := mfderiv IB IB c p
  have hy : y∈c.target := c.map_source (mem_chart_source E p)
  have he : Form.inChart (a • A) p = a • Form.inChart A p := by
    funext z
    ext xs
    rfl
  change (extDerivWithin (Form.inChart (a • A) p) c.target y).compContinuousLinearMap L=
    a • (extDerivWithin (Form.inChart A p) c.target y).compContinuousLinearMap L
  rw [he,extDerivWithin_smul a _ (c.open_target.uniqueDiffOn y hy)]
  ext xs
  rfl

/-- A genuine linear subspace of ordinary smooth native forms. -/
def bookNativeSmoothForms (k : ℕ) : Submodule ℝ (Form E B k) where
  carrier := { A | A.IsSmooth }
  zero_mem' := by
    show (0:Form E B k).IsSmooth
    intro p
    have h : Form.inChart (0:Form E B k) p=0 := by funext y; ext v; rfl
    rw [h]
    exact contDiffOn_const
  add_mem' := by
    intro A C hA hC
    exact (book_native_cech_smoothOn_univ _).mp (book_native_cech_form_add_smoothOn A C univ
      ((book_native_cech_smoothOn_univ _).mpr hA) ((book_native_cech_smoothOn_univ _).mpr hC))
  smul_mem' := by
    intro a A hA
    show (a • A).IsSmooth
    intro p
    have heq : Form.inChart (a • A) p=a • Form.inChart A p := by funext y; ext v; rfl
    rw [heq]
    exact ((show A.IsSmooth from hA) p).const_smul a

instance bookNativeSmoothForms_addCommGroup (k : ℕ) :
    AddCommGroup ↥(bookNativeSmoothForms (E:=E) (B:=B) k) :=
  Submodule.addCommGroup (bookNativeSmoothForms (E:=E) (B:=B) k)

variable [IsManifold 𝓘(ℝ,E) ∞ B]
local notation "S" => bookNativeSmoothForms (E:=E) (B:=B)

/-- The genuine exterior derivative, linear on the actual
smooth section submodule. -/
def bookNativeSmoothExterior (k : ℕ) : (S k) →ₗ[ℝ] (S (k+1)) where
  toFun A := ⟨Form.exteriorDerivative A.1,Ch16LocalExteriorCalculus.exteriorDerivative_isSmooth A.1 A.2⟩
  map_add' A C := by
    apply Subtype.ext
    funext p
    exact book_native_cech_patch_exterior_add A.1 C.1 univ isOpen_univ
      ((book_native_cech_smoothOn_univ _).mpr A.2) ((book_native_cech_smoothOn_univ _).mpr C.2) p (mem_univ p)
  map_smul' a A := by
    apply Subtype.ext
    exact book_native_form_exterior_smul a A.1

theorem book_native_smooth_exterior_square (k : ℕ) (A : S k) :
    bookNativeSmoothExterior (k+1) (bookNativeSmoothExterior k A)=0 := by
  apply Subtype.ext
  funext p
  exact book_native_cech_exterior_at_of_closed _ (Ch16LocalExteriorCalculus.exteriorDerivative_isClosed A.1 A.2) p

abbrev bookNativeClosedTwo : Submodule ℝ (S 2) :=
  LinearMap.ker (bookNativeSmoothExterior (E:=E) (B:=B) 2)

instance bookNativeClosedTwo_addCommGroup :
    AddCommGroup ↥(bookNativeClosedTwo (E:=E) (B:=B)) :=
  Submodule.addCommGroup (bookNativeClosedTwo (E:=E) (B:=B))

def bookNativeExactTwo : S 1 →ₗ[ℝ] bookNativeClosedTwo (E:=E) (B:=B) :=
  LinearMap.codRestrict _ (bookNativeSmoothExterior 1) (book_native_smooth_exterior_square 1)

abbrev BookNativeOrdinaryH2 :=
  (bookNativeClosedTwo (E:=E) (B:=B)) ⧸ LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))

def bookNativeClosedTwoFromForm (A : Form E B 2) (hA : A.IsSmooth) (hC : A.IsClosed) :
    bookNativeClosedTwo (E:=E) (B:=B) :=
  ⟨⟨A,hA⟩,by
    apply Subtype.ext
    funext p
    exact book_native_cech_exterior_at_of_closed A hC p⟩

theorem book_native_closed_two_actual_closed (A : bookNativeClosedTwo (E:=E) (B:=B)) :
    A.1.1.IsClosed := by
  apply book_native_cech_closed_of_exterior_zero A.1.1 A.1.2
  intro x
  exact congrFun (congrArg Subtype.val A.2) x

def bookNativeOrdinaryH2Class (A : bookNativeClosedTwo (E:=E) (B:=B)) :
    BookNativeOrdinaryH2 (E:=E) (B:=B) :=
  (LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))).mkQ A

/-- Equality really means an actual smooth global primitive
of the difference; no enlargement of the exact subspace. -/
theorem book_native_h2_eq_iff (A C : bookNativeClosedTwo (E:=E) (B:=B)) :
    bookNativeOrdinaryH2Class A=bookNativeOrdinaryH2Class C ↔
      ∃ θ : Form E B 1,θ.IsSmooth ∧ A.1.1-C.1.1=Form.exteriorDerivative θ := by
  let D := LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))
  change D.mkQ A=D.mkQ C ↔ _
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,LinearMap.mem_range]
  constructor
  · rintro ⟨θ,hθ⟩
    refine ⟨θ.1,θ.2,?_⟩
    exact (congrArg (fun v : bookNativeClosedTwo (E:=E) (B:=B) => v.1.1) hθ).symm
  · rintro ⟨θ,hθ,he⟩
    refine ⟨⟨θ,hθ⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he.symm

#print axioms bookNativeSmoothExterior
#print axioms book_native_smooth_exterior_square
#print axioms book_native_closed_two_actual_closed
#print axioms book_native_h2_eq_iff
end CannasHarness.Smooth.Ch30NativeChern

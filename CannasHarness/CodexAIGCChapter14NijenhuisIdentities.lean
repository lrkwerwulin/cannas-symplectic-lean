import CannasHarness.CodexAIGCDolbeault

/-! Homework 10.1, printed page 82: algebraic laws for the actual Nijenhuis expression. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open VectorField

namespace CannasHarness.Smooth.Ch14Nijenhuis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

abbrev Field (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ,E) p

def jField (J : AlmostComplexStructure E M) (V : Field E M) : Field E M :=
  fun x => J.endomorphism x (V x)

def nijenhuis (J : AlmostComplexStructure E M) (V W : Field E M) (p : M) :
    TangentSpace 𝓘(ℝ,E) p :=
  mlieBracket 𝓘(ℝ,E) (jField J V) (jField J W) p - mlieBracket 𝓘(ℝ,E) V W p -
    J.endomorphism p (mlieBracket 𝓘(ℝ,E) (jField J V) W p +
      mlieBracket 𝓘(ℝ,E) V (jField J W) p)

theorem nijenhuisVanishes_iff_eval (J : AlmostComplexStructure E M) :
    NijenhuisVanishes J ↔
      ∀ (V W : SmoothVectorField E M) (p : M), nijenhuis J V.atPoint W.atPoint p = 0 := Iff.rfl

theorem jField_jField (J : AlmostComplexStructure E M) (V : Field E M) :
    jField J (jField J V) = (-1 : ℝ) • V := by
  funext p
  change J.endomorphism p (J.endomorphism p (V p)) = (-1 : ℝ) • (V p)
  rw [J.square_neg, neg_one_smul]

theorem nijenhuis_eq_zero_of_bracket_commutes (J : AlmostComplexStructure E M)
    (V W : Field E M) (p : M)
    (h : ∀ X Y : Field E M, mlieBracket 𝓘(ℝ,E) (jField J X) Y p =
      J.endomorphism p (mlieBracket 𝓘(ℝ,E) X Y p)) :
    nijenhuis J V W p = 0 := by
  unfold nijenhuis
  rw [h V (jField J W), h V W, map_add, J.square_neg]
  abel

theorem nijenhuis_apply_jField [CompleteSpace E] (J : AlmostComplexStructure E M) (V : Field E M) (p : M)
    (hV : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V) p) :
    nijenhuis J V (jField J V) p = 0 := by
  unfold nijenhuis
  rw [jField_jField, mlieBracket_const_smul_right hV, mlieBracket_const_smul_right hV]
  have hsw := mlieBracket_swap_apply (I := 𝓘(ℝ,E)) (V := jField J V) (W := V) (x := p)
  rw [hsw]
  have hs (U : Field E M) : mlieBracket 𝓘(ℝ,E) U U p = 0 := by
    rw [mlieBracket_self]; rfl
  rw [hs, hs]
  simp

theorem jField_smul (J : AlmostComplexStructure E M) (W : Field E M) (f : M → ℝ) :
    jField J (f • W) = f • jField J W := by
  funext p
  change J.endomorphism p (f p • W p) = f p • J.endomorphism p (W p)
  exact map_smul _ _ _

theorem nijenhuis_smul_right [CompleteSpace E] (J : AlmostComplexStructure E M) (V W : Field E M)
    (p : M) (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p)
    (hW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W) p)
    (hJW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J W)) p) :
    nijenhuis J V (f • W) p = f p • nijenhuis J V W p := by
  unfold nijenhuis
  rw [jField_smul,
    mlieBracket_smul_right (V := jField J V) hf hJW,
    mlieBracket_smul_right (V := V) hf hW,
    mlieBracket_smul_right (V := jField J V) hf hW,
    mlieBracket_smul_right (V := V) hf hJW]
  simp only [map_add, map_smul, jField, J.square_neg, smul_neg, smul_sub, smul_add]
  abel

theorem nijenhuis_swap (J : AlmostComplexStructure E M) (V W : Field E M) (p : M) :
    nijenhuis J V W p = - nijenhuis J W V p := by
  unfold nijenhuis
  rw [mlieBracket_swap_apply (V := jField J V) (W := jField J W),
    mlieBracket_swap_apply (V := V) (W := W),
    mlieBracket_swap_apply (V := jField J V) (W := W),
    mlieBracket_swap_apply (V := V) (W := jField J W)]
  simp only [map_add, map_neg]
  abel

theorem nijenhuis_smul_left [CompleteSpace E] (J : AlmostComplexStructure E M) (V W : Field E M)
    (p : M) (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p)
    (hV : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V) p)
    (hJV : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J V)) p) :
    nijenhuis J (f • V) W p = f p • nijenhuis J V W p := by
  rw [nijenhuis_swap J (f • V) W, nijenhuis_smul_right J W V p f hf hV hJV,
    nijenhuis_swap J V W, smul_neg]

theorem jField_add (J : AlmostComplexStructure E M) (V W : Field E M) :
    jField J (V + W) = jField J V + jField J W := by
  funext p
  exact map_add _ _ _

theorem nijenhuis_add_right [CompleteSpace E] (J : AlmostComplexStructure E M)
    (V W U : Field E M) (p : M)
    (hW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W) p)
    (hU : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% U) p)
    (hJW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J W)) p)
    (hJU : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J U)) p) :
    nijenhuis J V (W + U) p = nijenhuis J V W p + nijenhuis J V U p := by
  unfold nijenhuis
  rw [jField_add,
    mlieBracket_add_right (V := jField J V) hJW hJU,
    mlieBracket_add_right (V := V) hW hU,
    mlieBracket_add_right (V := jField J V) hW hU,
    mlieBracket_add_right (V := V) hJW hJU]
  simp only [map_add]
  abel

theorem nijenhuis_add_left [CompleteSpace E] (J : AlmostComplexStructure E M)
    (V W U : Field E M) (p : M)
    (hW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W) p)
    (hU : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% U) p)
    (hJW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J W)) p)
    (hJU : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J U)) p) :
    nijenhuis J (W + U) V p = nijenhuis J W V p + nijenhuis J U V p := by
  rw [nijenhuis_swap J (W + U) V, nijenhuis_add_right J V W U p hW hU hJW hJU,
    nijenhuis_swap J W V, nijenhuis_swap J U V, neg_add]

end CannasHarness.Smooth.Ch14Nijenhuis

#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuisVanishes_iff_eval
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_eq_zero_of_bracket_commutes
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_apply_jField

#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_smul_right
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_swap
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_smul_left

#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_add_right
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_add_left

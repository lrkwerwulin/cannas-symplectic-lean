import CannasHarness.CodexAIGCChapter14ShiftedSlotProducts
import CannasHarness.CodexAIGCChapter14ArbitraryJPointwise

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch14SmoothTypes
open Ch15CoordinateExtDeriv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {k : ℕ}

/-- The scalar corresponding to the (i,k-i) bidegree. -/
def slotEigenvalue (i : Fin (k+1)) : ℂ :=
  Complex.I * ((i.val : ℂ) - ((k - i.val : ℕ) : ℂ))

theorem slotEigenvalue_injective (k : ℕ) :
    Function.Injective (@slotEigenvalue k) := by
  intro i j h
  have hm := congrArg Complex.im h
  simp only [slotEigenvalue, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, Complex.sub_re, Complex.natCast_re] at hm
  apply Fin.ext
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rw [Nat.cast_sub hi, Nat.cast_sub hj] at hm
  exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)

private def slotRoots (i : Fin (k+1)) : List ℂ :=
  ((Finset.univ.erase i).toList).map slotEigenvalue

private def scalarValue (roots : List ℂ) (z : ℂ) : ℂ :=
  (roots.map fun t => z-t).prod

private theorem onDiagonal (i : Fin (k+1)) :
    scalarValue (slotRoots i) (slotEigenvalue i) ≠ 0 := by
  unfold scalarValue
  apply List.prod_ne_zero
  intro hv
  obtain ⟨r, hr, hr0⟩ := List.mem_map.mp hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  exact hji ((slotEigenvalue_injective k (sub_eq_zero.mp hr0)).symm)

private theorem offDiagonal (i j : Fin (k+1)) (hji : j ≠ i) :
    scalarValue (slotRoots i) (slotEigenvalue j) = 0 := by
  unfold scalarValue
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨slotEigenvalue j, ?_, sub_self _⟩
  exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩), rfl⟩

/-- Lagrange interpolation in the genuine intrinsic slot operator. -/
def smoothBidegreeProjection (J : AlmostComplexStructure E M)
    (i : Fin (k+1)) (A : ComplexForm E M k) : ComplexForm E M k :=
  (scalarValue (slotRoots i) (slotEigenvalue i))⁻¹ • shiftedSlotProduct J (slotRoots i) A

theorem smoothBidegreeProjection_smooth (J : AlmostComplexStructure E M)
    (i : Fin (k+1)) (A : ComplexForm E M k) (hA : A.IsSmooth) :
    (smoothBidegreeProjection J i A).IsSmooth := by
  intro x
  let c := (scalarValue (slotRoots i) (slotEigenvalue i))⁻¹
  let B := shiftedSlotProduct J (slotRoots i) A
  refine ((shiftedSlotProduct_smooth J (slotRoots i) A hA x).const_smul c).congr ?_
  intro y _
  change c • ComplexForm.inChart B x y = ComplexForm.inChart (c • B) x y
  ext v
  rfl

private def shiftedLinearProduct (T : Module.End ℂ (E [⋀^Fin k]→L[ℝ] ℂ)) :
    List ℂ → Module.End ℂ (E [⋀^Fin k]→L[ℝ] ℂ)
  | [] => LinearMap.id
  | r :: rest => (T - r • LinearMap.id).comp (shiftedLinearProduct T rest)

private theorem shiftedSlotProduct_at (J : AlmostComplexStructure E M)
    (roots : List ℂ) (A : ComplexForm E M k) (x : M) :
    shiftedSlotProduct J roots A x =
      shiftedLinearProduct (slotActionEnd (E := E) (J.endomorphism x)) roots (A x) := by
  induction roots with
  | nil => rfl
  | cons r rest ih =>
    let T := slotActionEnd (E := E) (k := k) (J.endomorphism x)
    let B : E [⋀^Fin k]→L[ℝ] ℂ := shiftedSlotProduct J rest A x
    change T B - r • B =
      T (shiftedLinearProduct T rest (A x)) - r • (shiftedLinearProduct T rest (A x))
    change B = shiftedLinearProduct T rest (A x) at ih
    rw [ih]

private theorem shiftedLinearProduct_eigen (T : Module.End ℂ (E [⋀^Fin k]→L[ℝ] ℂ))
    (roots : List ℂ) (B : E [⋀^Fin k]→L[ℝ] ℂ) (z : ℂ) (hB : T B = z • B) :
    shiftedLinearProduct T roots B = scalarValue roots z • B := by
  induction roots with
  | nil => simp [shiftedLinearProduct, scalarValue]
  | cons r rest ih =>
    let q := scalarValue rest z
    change T (shiftedLinearProduct T rest B) - r • (shiftedLinearProduct T rest B) =
      ((z-r)*q) • B
    change shiftedLinearProduct T rest B = q • B at ih
    rw [ih, map_smul, hB, smul_smul, smul_smul]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring

/-- On any genuine pointwise decomposition, the normalized intrinsic
projector recovers the indicated component. -/
theorem smoothBidegreeProjection_recovers (J : AlmostComplexStructure E M)
    (A : ComplexForm E M k) (x : M) (i : Fin (k+1))
    (b : Fin (k+1) → E [⋀^Fin k]→L[ℝ] ℂ)
    (hb : ∀ j, PointwiseBidegree (E := E) (J.endomorphism x) j.val (k-j.val) (b j))
    (hs : ∑ j, b j = A x) : smoothBidegreeProjection J i A x = b i := by
  let T := slotActionEnd (E := E) (k := k) (J.endomorphism x)
  let P := shiftedLinearProduct T (slotRoots i)
  let d := scalarValue (slotRoots i) (slotEigenvalue i)
  let C : E [⋀^Fin k]→L[ℝ] ℂ := A x
  change d⁻¹ • (show E [⋀^Fin k]→L[ℝ] ℂ from shiftedSlotProduct J (slotRoots i) A x) = b i
  rw [shiftedSlotProduct_at]
  change d⁻¹ • P C = b i
  change ∑ j, b j = C at hs
  rw [← hs, map_sum]
  have har (j : Fin (k+1)) : T (b j) = slotEigenvalue j • b j :=
    (Module.End.mem_eigenspace_iff.mp ((pointwiseBidegree_iff_eigenspace _ _ _ _).mp (hb j)).2)
  have hp : ∀ j, P (b j) = if j = i then d • b i else 0 := by
    intro j
    change shiftedLinearProduct T (slotRoots i) (b j) = _
    rw [shiftedLinearProduct_eigen T _ _ _ (har j)]
    by_cases h : j = i
    · subst j
      exact (if_pos (Eq.refl i)).symm
    · rw [offDiagonal i j h, if_neg h]
      ext v
      change (0 : ℂ) * b j v = 0
      exact zero_mul _
  simp only [hp, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  rw [inv_mul_cancel₀ (onDiagonal i), one_smul]

/-- The full §14.2 smooth section decomposition on an arbitrary
finite-dimensional almost-complex manifold. -/
theorem smoothBidegreeDecomposition [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) : smoothBidegreeDecompositionStatement J := by
  intro k A hA
  let C := fun i => smoothBidegreeProjection J (k := k) i A
  have hlocal (x : M) :
      ∃ b : Fin (k+1) → E [⋀^Fin k]→L[ℝ] ℂ,
        (∀ j, PointwiseBidegree (E := E) (J.endomorphism x) j.val (k-j.val) (b j)) ∧
        (∑ j, b j) = A x :=
    pointwise_bidegree_complete (E := E) (J.endomorphism x) (J.square_neg x) (A x)
  have hc (i : Fin (k+1)) : (C i).HasBidegree J i.val (k-i.val) := by
    apply (hasBidegree_iff_pointwise J _ _ _).mpr
    refine ⟨by omega, fun x => ?_⟩
    obtain ⟨b,hb,hs⟩ := hlocal x
    rw [show C i x = b i from smoothBidegreeProjection_recovers J A x i b hb hs]
    exact hb i
  let c : SmoothComponents J k := fun i => ⟨C i, smoothBidegreeProjection_smooth J i A hA, hc i⟩
  have hsum : (∑ i, (c i).val) = A := by
    funext x
    simp only [Finset.sum_apply]
    obtain ⟨b,hb,hs⟩ := hlocal x
    change (∑ i, (show E [⋀^Fin k]→L[ℝ] ℂ from C i x)) =
      (show E [⋀^Fin k]→L[ℝ] ℂ from A x)
    rw [← hs]
    exact Finset.sum_congr rfl fun i _ => smoothBidegreeProjection_recovers J A x i b hb hs
  exact ⟨c, hsum, fun d hd => smoothComponents_unique J d c (hd.trans hsum.symm)⟩

#print axioms smoothBidegreeProjection_smooth
#print axioms smoothBidegreeProjection_recovers
#print axioms smoothBidegreeDecomposition
end CannasHarness.Smooth.Ch14SmoothTypes

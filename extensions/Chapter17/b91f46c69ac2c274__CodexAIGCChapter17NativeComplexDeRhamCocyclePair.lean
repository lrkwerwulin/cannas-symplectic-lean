import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamSpans
import CannasHarness.CodexAIGCChapter30CircleOrdinaryDeRhamPrerequisites

/-! Actual positive-degree real/complex de Rham quotient comparison.
It is a differential-form theorem independent of Hodge theory. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison
open Ch30Chern

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem complexCycle_iff_realImag {k : ℕ} (A : ComplexForm E M k) :
    A ∈ complexDeRhamCocycles (E := E) (M := M) k ↔
      (realImagFormEquiv k A).1 ∈ deRhamCocycles E M univ k ∧
      (realImagFormEquiv k A).2 ∈ deRhamCocycles E M univ k := by
  rw [mem_nativeComplexCocycles_iff,mem_globalDeRhamCocycles_iff (realImagFormEquiv k A).1,
    mem_globalDeRhamCocycles_iff (realImagFormEquiv k A).2]
  constructor
  · rintro ⟨hA,hDA⟩
    obtain ⟨ha,hb⟩ := (realImagFormEquiv_smooth_iff A).mp hA
    have he := realImagFormEquiv_exteriorDerivative A hA
    rw [hDA,map_zero] at he
    exact ⟨⟨ha,(congrArg Prod.fst he).symm⟩,⟨hb,(congrArg Prod.snd he).symm⟩⟩
  · rintro ⟨⟨ha,hDa⟩,⟨hb,hDb⟩⟩
    have hA := (realImagFormEquiv_smooth_iff A).mpr ⟨ha,hb⟩
    refine ⟨hA,(realImagFormEquiv (k+1)).injective ?_⟩
    rw [realImagFormEquiv_exteriorDerivative A hA,map_zero,hDa,hDb]
    rfl

theorem complexBoundary_iff_realImag {k : ℕ} (A : ComplexForm E M (k+1)) :
    A ∈ complexDeRhamBoundaries (E := E) (M := M) (k+1) ↔
      (realImagFormEquiv (k+1) A).1 ∈ deRhamBoundaries E M univ (k+1) ∧
      (realImagFormEquiv (k+1) A).2 ∈ deRhamBoundaries E M univ (k+1) := by
  rw [mem_nativeComplexBoundaries_iff,mem_globalDeRhamBoundaries_iff (realImagFormEquiv (k+1) A).1,
    mem_globalDeRhamBoundaries_iff (realImagFormEquiv (k+1) A).2]
  constructor
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨hR,hI⟩ := (realImagFormEquiv_smooth_iff B).mp hB
    rw [realImagFormEquiv_exteriorDerivative B hB]
    exact ⟨⟨_,hR,rfl⟩,⟨_,hI,rfl⟩⟩
  · rintro ⟨⟨B,hB,hBD⟩,⟨C,hC,hCD⟩⟩
    let W := (realImagFormEquiv (E := E) (M := M) k).symm (B,C)
    have hW : realImagFormEquiv k W = (B,C) := (realImagFormEquiv k).apply_symm_apply (B,C)
    have hs : W.IsSmooth := (realImagFormEquiv_smooth_iff W).mpr (by rw [hW]; exact ⟨hB,hC⟩)
    refine ⟨W,hs,(realImagFormEquiv (k+1)).injective ?_⟩
    rw [realImagFormEquiv_exteriorDerivative W hs,hW]
    exact Prod.ext hBD hCD

private abbrev RZ (k : ℕ) := deRhamCocycles E M univ k
private abbrev CZ (k : ℕ) := complexDeRhamCocycles (E := E) (M := M) k

/-- The exact real/imag formulas restrict to the original cocycle carriers. -/
def complexCocyclesRealEquiv (k : ℕ) :
    CZ (E := E) (M := M) k ≃ₗ[ℝ] (RZ (E := E) (M := M) k × RZ (E := E) (M := M) k) where
  toFun A :=
    let h := (complexCycle_iff_realImag A.val).mp A.property
    (⟨(realImagFormEquiv k A.val).1,h.1⟩,⟨(realImagFormEquiv k A.val).2,h.2⟩)
  invFun XY := ⟨(realImagFormEquiv k).symm (XY.1.val,XY.2.val),by
    apply (complexCycle_iff_realImag _).mpr
    rw [(realImagFormEquiv k).apply_symm_apply]
    exact ⟨XY.1.property,XY.2.property⟩⟩
  left_inv A := Subtype.ext ((realImagFormEquiv k).symm_apply_apply A.val)
  right_inv XY := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((realImagFormEquiv k).apply_symm_apply (XY.1.val,XY.2.val))))
    (Subtype.ext (congrArg Prod.snd ((realImagFormEquiv k).apply_symm_apply (XY.1.val,XY.2.val))))
  map_add' A B := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((realImagFormEquiv k).map_add A.val B.val)))
    (Subtype.ext (congrArg Prod.snd ((realImagFormEquiv k).map_add A.val B.val)))
  map_smul' r A := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((realImagFormEquiv k).map_smul r A.val)))
    (Subtype.ext (congrArg Prod.snd ((realImagFormEquiv k).map_smul r A.val)))

end CannasHarness.Smooth.Ch17CoefficientComparison

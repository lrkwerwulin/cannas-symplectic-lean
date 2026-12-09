import CannasHarness.CodexAIGCChapter14SmoothBidegreeProjection
import CannasHarness.CodexAIGCUnnumbered15DolbeaultSquares

/-! Cannas da Silva §14.2: smooth components of the actual exterior
derivative, including the two named Dolbeault components. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch14SmoothTypes

open Ch15GlobalPointwise Ch15ChartNaturality
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The canonical projector satisfies the original, unbundled component relation. -/
theorem smoothBidegreeProjection_isComponent {k : ℕ} (J : AlmostComplexStructure E M)
    (A : ComplexForm E M k) (hA : A.IsSmooth) (i : Fin (k+1)) :
    A.IsComponent J i (smoothBidegreeProjection J i A) := by
  obtain ⟨b, hb, _⟩ := smoothBidegreeDecomposition J k A hA
  refine ⟨fun j => (b j).val, fun j => (b j).property.2, hb, ?_⟩
  funext x
  symm
  apply smoothBidegreeProjection_recovers J A x i (fun j => (b j).val x)
  · intro j
    exact ((Ch15CoordinateExtDeriv.hasBidegree_iff_pointwise J _ _ _).mp
      (b j).property.2).2 x
  · have hx := congrArg (fun B : ComplexForm E M k => B x) hb
    simp only [Finset.sum_apply] at hx
    exact hx

/-- The i-th smooth type component of the actual exterior derivative. -/
def exteriorDerivativeComponent {k : ℕ} (J : AlmostComplexStructure E M)
    (A : ComplexForm E M k) (i : Fin ((k+1)+1)) : ComplexForm E M (k+1) :=
  smoothBidegreeProjection J i A.exteriorDerivative

/-- Every component is smooth, has its prescribed type, and is the
unique component in the literal source relation. Their full sum is d. -/
theorem exteriorDerivativeComponents {k : ℕ} (J : AlmostComplexStructure E M)
    (A : ComplexForm E M k) (hA : A.IsSmooth) :
    (∑ i, exteriorDerivativeComponent J A i) = A.exteriorDerivative ∧
    ∀ i, (exteriorDerivativeComponent J A i).IsSmooth ∧
      (exteriorDerivativeComponent J A i).HasBidegree J i.val ((k+1)-i.val) ∧
      ∀ B, A.exteriorDerivative.IsComponent J i B ↔ B = exteriorDerivativeComponent J A i := by
  have hd := exteriorDerivative_isSmooth A hA
  obtain ⟨b, hb, _⟩ := smoothBidegreeDecomposition J (k+1) A.exteriorDerivative hd
  have he (i) : (b i).val = exteriorDerivativeComponent J A i :=
    complexForm_isComponent_unique J
      ⟨fun j => (b j).val, fun j => (b j).property.2, hb, rfl⟩
      (smoothBidegreeProjection_isComponent J _ hd i)
  refine ⟨?_, fun i => ⟨?_, ?_, fun B => ⟨?_, ?_⟩⟩⟩
  · simpa only [he] using hb
  · rw [← he i]
    exact (b i).property.1
  · rw [← he i]
    exact (b i).property.2
  · intro hB
    exact complexForm_isComponent_unique J hB (smoothBidegreeProjection_isComponent J _ hd i)
  · rintro rfl
    exact smoothBidegreeProjection_isComponent J _ hd i

/-- ∂ is the (r+1,s) projection, irrespective of integrability. -/
def nativeDel {r s : ℕ} (J : AlmostComplexStructure E M) (A : ComplexForm E M (r+s)) :
    ComplexForm E M (r+(s+1)) :=
  exteriorDerivativeComponent J A ⟨r+1, by change r+1 < r+s+1+1; omega⟩

/-- ∂̄ is the (r,s+1) projection, irrespective of integrability. -/
def nativeDelBar {r s : ℕ} (J : AlmostComplexStructure E M) (A : ComplexForm E M (r+s)) :
    ComplexForm E M (r+(s+1)) :=
  exteriorDerivativeComponent J A ⟨r, by change r < r+s+1+1; omega⟩

theorem nativeDel_pair {r s : ℕ} (J : AlmostComplexStructure E M)
    (A : ComplexForm E M (r+s)) (hA : A.IsSmooth) :
    IsDel J A (nativeDel J A) ∧ (nativeDel J A).IsSmooth ∧
      (nativeDel J A).HasBidegree J (r+1) s ∧
    IsDelBar J A (nativeDelBar J A) ∧ (nativeDelBar J A).IsSmooth ∧
      (nativeDelBar J A).HasBidegree J r (s+1) := by
  let i : Fin (((r+s)+1)+1) := ⟨r+1, by omega⟩
  let j : Fin (((r+s)+1)+1) := ⟨r, by omega⟩
  obtain ⟨hiS, hiT, hi⟩ := (exteriorDerivativeComponents J A hA).2 i
  obtain ⟨hjS, hjT, hj⟩ := (exteriorDerivativeComponents J A hA).2 j
  have hi' : (r+s)+1-i.val = s := by dsimp [i]; omega
  have hj' : (r+s)+1-j.val = s+1 := by dsimp [j]; omega
  rw [hi'] at hiT
  rw [hj'] at hjT
  exact ⟨(hi _).mpr rfl, hiS, hiT, (hj _).mpr rfl, hjS, hjT⟩

section CompatibleComplexCharts

open Ch15CoordinateExtDeriv
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Ch15Chart n) X]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ X]

/-- In the already verified compatible complex-chart setting, the actual
canonical components agree with the two-term split and all other components
vanish. No such vanishing is assumed for a general almost complex structure. -/
theorem exteriorDerivativeComponents_of_sameAtlasCompatible
    (J : AlmostComplexStructure (Ch15Chart n) X) (hJ : SameAtlasCompatible J)
    (r s : ℕ) (A : FormsOfBidegree J r s) :
    A.val.exteriorDerivative = nativeDel J A.val + nativeDelBar J A.val ∧
    ∀ i : Fin ((r+s)+1+1), i.val ≠ r+1 → i.val ≠ r →
      exteriorDerivativeComponent J A.val i = 0 := by
  obtain ⟨B,D,hs,hB,hD⟩ := exteriorDerivative_exists_global_pointwise J hJ r s A
  let p : Fin ((r+s)+1+1) := ⟨r+1, by omega⟩
  let q : Fin ((r+s)+1+1) := ⟨r, by omega⟩
  have hpq : p ≠ q := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [p,q] at hh
    omega
  have hp : (r+s)+1-p.val = s := by dsimp [p]; omega
  have hq : (r+s)+1-q.val = s+1 := by dsimp [q]; omega
  have H := complexForm_twoComponents J p q hpq (by rwa [hp]) (by rwa [hq]) hs
  have hp' := ((exteriorDerivativeComponents J A.val A.property.1).2 p).2.2 B
  have hq' := ((exteriorDerivativeComponents J A.val A.property.1).2 q).2.2 D
  refine ⟨?_, fun i hip hiq => ?_⟩
  · exact hs.trans (congrArg₂ (· + ·) (hp'.mp H.1) (hq'.mp H.2.1))
  · exact (((exteriorDerivativeComponents J A.val A.property.1).2 i).2.2 0).mp
      (H.2.2 i (fun h => hip (congrArg Fin.val h)) (fun h => hiq (congrArg Fin.val h))) |>.symm

end CompatibleComplexCharts

end CannasHarness.Smooth.Ch14SmoothTypes

#print axioms CannasHarness.Smooth.Ch14SmoothTypes.smoothBidegreeProjection_isComponent
#print axioms CannasHarness.Smooth.Ch14SmoothTypes.exteriorDerivativeComponents
#print axioms CannasHarness.Smooth.Ch14SmoothTypes.nativeDel_pair
#print axioms CannasHarness.Smooth.Ch14SmoothTypes.exteriorDerivativeComponents_of_sameAtlasCompatible

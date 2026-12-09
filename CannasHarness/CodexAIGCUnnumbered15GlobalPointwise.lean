import CannasHarness.CodexAIGCUnnumbered15PureChartDerivative

/-! §15.3, PDF95:b003–b005. Under explicit same-atlas compatibility,
a smooth pure form's actual derivative splits into unique sections of
the shifted bidegrees. This does not assert smoothness of the outputs. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch15GlobalPointwise

open Ch15CoordinateExtDeriv

section Uniqueness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}

/-- Any two finite bidegree decompositions of the same section agree.
No smoothness or atlas compatibility is needed for uniqueness. -/
theorem complexForm_bidegreeSum_unique (J : AlmostComplexStructure E M)
    (a b : Fin (k+1) → ComplexForm E M k)
    (ha : ∀ i, ComplexForm.HasBidegree J i.val (k-i.val) (a i))
    (hb : ∀ i, ComplexForm.HasBidegree J i.val (k-i.val) (b i))
    (hsum : ∑ i, a i = ∑ i, b i) : a = b := by
  funext i x
  have hx : (∑ j, a j x) = ∑ j, b j x := by
    simpa only [Finset.sum_apply] using
      congrArg (fun A : ComplexForm E M k => A x) hsum
  have h := pointwiseBidegree_sum_unique (E := E) (J.endomorphism x)
    (fun j => a j x) (fun j => b j x)
    (fun j => ((hasBidegree_iff_pointwise J _ _ (a j)).mp (ha j)).2 x)
    (fun j => ((hasBidegree_iff_pointwise J _ _ (b j)).mp (hb j)).2 x) hx
  exact congrFun h i

/-- The pre-existing `IsComponent` relation is single-valued on actual
sections, not merely on smooth forms with a chosen decomposition. -/
theorem complexForm_isComponent_unique (J : AlmostComplexStructure E M)
    {A B C : ComplexForm E M k} {i : Fin (k+1)}
    (hB : ComplexForm.IsComponent J A i B) (hC : ComplexForm.IsComponent J A i C) :
    B = C := by
  obtain ⟨b, hb, hbs, rfl⟩ := hB
  obtain ⟨c, hc, hcs, rfl⟩ := hC
  exact congrFun (complexForm_bidegreeSum_unique J b c hb hc (hbs.trans hcs.symm)) i

/-- A two-type decomposition is a pair of components in the exact
pre-existing definition, filling all other components with zero. -/
theorem complexForm_twoComponents (J : AlmostComplexStructure E M)
    {A B C : ComplexForm E M k} (i j : Fin (k+1)) (hij : i ≠ j)
    (hB : ComplexForm.HasBidegree J i.val (k-i.val) B)
    (hC : ComplexForm.HasBidegree J j.val (k-j.val) C) (hA : A = B+C) :
    ComplexForm.IsComponent J A i B ∧ ComplexForm.IsComponent J A j C ∧
      ∀ t, t ≠ i → t ≠ j → ComplexForm.IsComponent J A t 0 := by
  let f : Fin (k+1) → ComplexForm E M k :=
    fun t => (if t = i then B else 0) + (if t = j then C else 0)
  have hi : f i = B := by simp [f, hij]
  have hj : f j = C := by simp [f, Ne.symm hij]
  have hf (t : Fin (k+1)) : ComplexForm.HasBidegree J t.val (k-t.val) (f t) := by
    rcases eq_or_ne t i with rfl | ht
    · rwa [hi]
    rcases eq_or_ne t j with rfl | hu
    · rwa [hj]
    have h : f t = 0 := by simp [f, ht, hu]
    rw [h]
    exact ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt), by simp⟩
  have hs : ∑ t, f t = A := by
    rw [hA]
    simp [f, Finset.sum_add_distrib]
  exact ⟨⟨f, hf, hs, hi⟩, ⟨f, hf, hs, hj⟩, fun t ht hu =>
    ⟨f, hf, hs, by simp [f, ht, hu]⟩⟩

end Uniqueness

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

/-- The actual forward differential of every chart intertwines the
chosen almost-complex structure with ordinary multiplication by i,
at every point of that chart's source. -/
def SameAtlasCompatible (J : AlmostComplexStructure (Ch15Chart n) M) : Prop :=
  ∀ (x : M) (z : M), z ∈ (chartAt (Ch15Chart n) x).source → ∀ v : Ch15Chart n,
    let C := Ch15Chart n
    let A := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C x) z
    A (J.endomorphism z v) = Ch15Wirtinger.mulI (A v)

/-- A smooth pure form's actual exterior derivative has both global
shifted-type sections under same-atlas compatibility. -/
theorem exteriorDerivative_exists_global_pointwise
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J)
    (p q : ℕ) (A : FormsOfBidegree J p q) :
    ∃ B C : ComplexForm (Ch15Chart n) M (p+(q+1)),
      ComplexForm.exteriorDerivative A.1 = B + C ∧
      ComplexForm.HasBidegree J (p+1) q B ∧
      ComplexForm.HasBidegree J p (q+1) C := by
  let i : Fin ((p+q)+1) := ⟨p, by omega⟩
  have hi : (p+q)-i.val = q := by change (p+q)-p=q; omega
  have hA : ComplexForm.HasBidegree J i.val ((p+q)-i.val) A.1 := by
    rw [hi]
    exact A.2.2
  have h (x : M) :
      ∃ B C : Ch15Chart n [⋀^Fin (p+(q+1))]→L[ℝ] ℂ,
        ComplexForm.exteriorDerivative A.1 x = B + C ∧
        PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) (p+1) q B ∧
        PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) p (q+1) C := by
    obtain ⟨ B, C, hsum, hB, hC ⟩ :=
      Ch15WirtingerBasis.exteriorDerivative_pure_bidegrees_at_compatibleChart
        (n := n) (k := p+q) (M := M) J A.1 A.2.1 x i hA (hJ x)
    rw [hi] at hB hC
    exact ⟨B, C, hsum, hB, hC⟩
  choose B C hsum hB hC using h
  exact ⟨B, C, funext hsum,
    (hasBidegree_iff_pointwise J _ _ B).2 ⟨by omega, hB⟩,
    (hasBidegree_iff_pointwise J _ _ C).2 ⟨by omega, hC⟩⟩

/-- The literal existing `ExteriorDerivativeSplits` statement holds under
the same-atlas hypothesis. Its output components are actual sections;
the statement does not say they are smooth. -/
theorem exteriorDerivativeSplits_of_sameAtlasCompatible
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J) :
    ExteriorDerivativeSplits J := by
  intro p q A
  obtain ⟨B, C, hsum, hB, hC⟩ := exteriorDerivative_exists_global_pointwise J hJ p q A
  let i : Fin (p+(q+1)+1) := ⟨p+1, by omega⟩
  let j : Fin (p+(q+1)+1) := ⟨p, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv : p+1 = p := congrArg Fin.val h
    omega
  have hi : p+(q+1)-i.val = q := by change p+(q+1)-(p+1)=q; omega
  have hj : p+(q+1)-j.val = q+1 := by change p+(q+1)-p=q+1; omega
  obtain ⟨h₁, h₂, _⟩ := complexForm_twoComponents J i j hij (by rwa [hi]) (by rwa [hj]) hsum
  exact ⟨B, C, h₁, h₂, hsum⟩

/-- Existence and uniqueness of the global Dolbeault pair as sections. -/
theorem existsUnique_dolbeaultPair_of_sameAtlasCompatible
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J)
    (p q : ℕ) (A : FormsOfBidegree J p q) :
    ∃! U : ComplexForm (Ch15Chart n) M (p+(q+1)) × ComplexForm (Ch15Chart n) M (p+(q+1)),
      IsDel J A.1 U.1 ∧ IsDelBar J A.1 U.2 ∧ ComplexForm.exteriorDerivative A.1 = U.1 + U.2 := by
  obtain ⟨B, C, hB, hC, h⟩ := exteriorDerivativeSplits_of_sameAtlasCompatible J hJ p q A
  exact ⟨(B,C), ⟨hB,hC,h⟩, fun _ hu =>
    Prod.ext (complexForm_isComponent_unique J hu.1 hB)
      (complexForm_isComponent_unique J hu.2.1 hC)⟩

/-- The (2,0) component of the differential of any smooth (0,1) form
is exactly zero; this is one direction of the pre-existing statement,
not the converse integrability criterion. -/
theorem noTwentyComponentOnZeroOne_of_sameAtlasCompatible
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J) :
    NoTwentyComponentOnZeroOne J := by
  intro A
  obtain ⟨B,C,h,hB,hC⟩ := exteriorDerivative_exists_global_pointwise J hJ 0 1 A
  exact (complexForm_twoComponents J (1 : Fin 3) (0 : Fin 3) (by decide) hB hC h).2.2
    2 (by decide) (by decide)

end Chart

#print axioms complexForm_bidegreeSum_unique
#print axioms complexForm_isComponent_unique
#print axioms complexForm_twoComponents
#print axioms exteriorDerivative_exists_global_pointwise
#print axioms exteriorDerivativeSplits_of_sameAtlasCompatible
#print axioms existsUnique_dolbeaultPair_of_sameAtlasCompatible
#print axioms noTwentyComponentOnZeroOne_of_sameAtlasCompatible

end CannasHarness.Smooth.Ch15GlobalPointwise

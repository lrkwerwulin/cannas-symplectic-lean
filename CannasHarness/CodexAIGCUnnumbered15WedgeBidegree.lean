import CannasHarness.CodexAIGCUnnumbered15CoordinateExterior

/-! §15.3, printed p.87 / PDF95 b003: type addition for the actual
insertion wedge in the finite chart coefficient rule. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Manifold ContDiff

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- Insertion action of an endomorphism in all argument slots. -/
def slotAction (J : E →L[ℝ] E) (A : E [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → E) : ℂ :=
  ∑ j, A (Function.update v j (J (v j)))

/-- The slot derivation satisfies the Leibniz rule on the actual insertion
wedge with a covector; neither factor needs to be an eigenvector. -/
theorem slotAction_covectorWedge (J : E →L[ℝ] E) (L : E →L[ℝ] ℂ)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k+1) → E) :
    slotAction J (covectorWedge L A) v =
      ∑ i : Fin (k+1), (-1 : ℤ) ^ (i : ℕ) •
        (L (J (v i)) * A (i.removeNth v) +
          L (v i) * slotAction J A (i.removeNth v)) := by
  unfold slotAction
  simp only [covectorWedge_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [Fin.sum_univ_succAbove _ i]
  rw [Function.update_self, Fin.removeNth_update, zsmul_add, Finset.mul_sum,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hneq : i ≠ i.succAbove j := (Fin.succAbove_ne i j).symm
  rw [Function.update_of_ne hneq, Fin.removeNth_update_succAbove]
  rfl

/-- Pointwise version of the project's `ComplexForm.HasBidegree`,
on the chart model or on a single tangent fiber. -/
def PointwiseBidegree (J : E →L[ℝ] E) (p q : ℕ)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
  p + q = k ∧ ∀ v, slotAction J A v = Complex.I * ((p : ℂ) - (q : ℂ)) * A v

/-- Wedge with a covector of eigenvalue `a` shifts the slot eigenvalue by `a`. -/
theorem slotAction_covectorWedge_eigen (J : E →L[ℝ] E) (L : E →L[ℝ] ℂ)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) {a b : ℂ}
    (h₁ : ∀ u, L (J u) = a * L u)
    (h₂ : ∀ v, slotAction J A v = b * A v)
    (v : Fin (k+1) → E) :
    slotAction J (covectorWedge L A) v = (a+b) * covectorWedge L A v := by
  rw [slotAction_covectorWedge, covectorWedge_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [h₁, h₂, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ]
  simp only [smul_eq_mul]
  ring

theorem covectorWedge_bidegree_ten (J : E →L[ℝ] E) {L : E →L[ℝ] ℂ}
    {p q : ℕ} {A : E [⋀^Fin k]→L[ℝ] ℂ}
    (hL : L ∈ ch14CotangentType J Complex.I) (hA : PointwiseBidegree J p q A) :
    PointwiseBidegree J (p+1) q (covectorWedge L A) := by
  obtain ⟨h, hA⟩ := hA
  refine ⟨by omega, fun v => ?_⟩
  rw [slotAction_covectorWedge_eigen J L A ((ch14CotangentType_mem _ _ _).1 hL) hA]
  push_cast
  ring

theorem covectorWedge_bidegree_zeroOne (J : E →L[ℝ] E) {L : E →L[ℝ] ℂ}
    {p q : ℕ} {A : E [⋀^Fin k]→L[ℝ] ℂ}
    (hL : L ∈ ch14CotangentType J (-Complex.I)) (hA : PointwiseBidegree J p q A) :
    PointwiseBidegree J p (q+1) (covectorWedge L A) := by
  obtain ⟨h, hA⟩ := hA
  refine ⟨by omega, fun v => ?_⟩
  rw [slotAction_covectorWedge_eigen J L A ((ch14CotangentType_mem _ _ _).1 hL) hA]
  push_cast
  ring

/-- The pointwise condition is precisely the existing condition on every
tangent fiber, not an alternative notion of type. -/
theorem hasBidegree_iff_pointwise {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : AlmostComplexStructure E M) (p q : ℕ) (A : ComplexForm E M k) :
    ComplexForm.HasBidegree J p q A ↔
      p + q = k ∧ ∀ x : M, PointwiseBidegree (E := E) (J.endomorphism x) p q (A x) := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun x => ⟨hk, h x⟩⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun x => (h x).2⟩

/-- A finite sum of pointwise forms of a fixed bidegree has that bidegree.
Keeping the degree equality explicit also covers an empty family. -/
theorem pointwiseBidegree_sum {ι : Type*} (S : Finset ι)
    (J : E →L[ℝ] E) {p q : ℕ} (hpq : p+q=k)
    (A : ι → E [⋀^Fin k]→L[ℝ] ℂ)
    (hA : ∀ i ∈ S, PointwiseBidegree J p q (A i)) :
    PointwiseBidegree J p q (∑ i ∈ S, A i) := by
  refine ⟨hpq, fun v => ?_⟩
  unfold slotAction
  simp only [ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (hA i hi).2 v)

/-- The two actual finite coordinate sums of b003 have the predicted shifted
types whenever their fixed coordinate shapes have the original type.
There is no claim that such an expansion exists for each form. -/
theorem wirtingerWedgeSums_bidegrees {ι : Type*} (S : Finset ι) {n p q : ℕ}
    (hpq : p+q=k) (D : ι → Ch15Chart n →L[ℝ] ℂ)
    (A : ι → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ)
    (hA : ∀ i ∈ S, PointwiseBidegree Ch15Wirtinger.mulI p q (A i)) :
    PointwiseBidegree Ch15Wirtinger.mulI (p+1) q
      (∑ i ∈ S, covectorWedge (ch14CotangentTen Ch15Wirtinger.mulI (D i)) (A i)) ∧
    PointwiseBidegree Ch15Wirtinger.mulI p (q+1)
      (∑ i ∈ S, covectorWedge (ch14CotangentZeroOne Ch15Wirtinger.mulI (D i)) (A i)) := by
  have hJ (v : Ch15Chart n) : Ch15Wirtinger.mulI (Ch15Wirtinger.mulI v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  constructor
  · refine pointwiseBidegree_sum S _ (by omega) _ (fun i hi => ?_)
    exact covectorWedge_bidegree_ten _ (ch14CotangentTen_mem _ hJ _) (hA i hi)
  · refine pointwiseBidegree_sum S _ (by omega) _ (fun i hi => ?_)
    exact covectorWedge_bidegree_zeroOne _ (ch14CotangentZeroOne_mem _ hJ _) (hA i hi)

#print axioms slotAction_covectorWedge
#print axioms slotAction_covectorWedge_eigen
#print axioms hasBidegree_iff_pointwise
#print axioms covectorWedge_bidegree_ten
#print axioms covectorWedge_bidegree_zeroOne
#print axioms pointwiseBidegree_sum
#print axioms wirtingerWedgeSums_bidegrees

end CannasHarness.Smooth.Ch15CoordinateExtDeriv

/-! Transport of the literal slot-sum condition by a real-linear map
intertwining the two complex structures. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pullback through an intertwining differential preserves the bidegree
eigencondition on complex-valued real alternating forms. -/
theorem pullback_slotEigen (A : E →L[ℝ] F) (JE : E →L[ℝ] E) (JF : F →L[ℝ] F)
    (hA : ∀ u, A (JE u) = JF (A u))
    (B : F [⋀^Fin k]→L[ℝ] ℂ) (c : ℂ)
    (hB : ∀ v : Fin k → F,
      (∑ j, B (Function.update v j (JF (v j)))) = c * B v)
    (v : Fin k → E) :
    (∑ j, (B.compContinuousLinearMap A) (Function.update v j (JE (v j)))) =
      c * (B.compContinuousLinearMap A) v := by
  change (∑ j, B (A ∘ Function.update v j (JE (v j)))) = c * B (A ∘ v)
  rw [← hB (A ∘ v)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext t
  by_cases h : t = j
  · subst t
    simp only [Function.comp_apply, Function.update_self]
    exact hA (v j)
  · simp [Function.update_of_ne h]

#print axioms pullback_slotEigen

end CannasHarness.Smooth.Ch15CoordinateExtDeriv


namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv
open scoped BigOperators Manifold ContDiff
open Set

section Center
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

set_option maxHeartbeats 1200000 in
/-- Both literal summands from §15.3 have the predicted types on the actual
tangent fiber when the supplied coordinate representation uses fixed forms
of one bidegree and the chosen chart intertwines the complex structures. -/
theorem atlasWirtingerWedgeSums_bidegrees {ι : Type*} (S : Finset ι)
    (J : AlmostComplexStructure (Ch15Chart n) M)
    (β : ComplexForm (Ch15Chart n) M k) (x : M) {p q : ℕ} (hpq : p + q = k)
    (b : ι → Ch15Chart n → ℂ)
    (basisForms : ι → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ)
    (hrep : EqOn (ComplexForm.inChart β x) (fun y => ∑ i ∈ S, b i y • basisForms i)
      (chartAt (Ch15Chart n) x).target)
    (hb : ∀ i ∈ S, DifferentiableWithinAt ℝ (b i) (chartAt (Ch15Chart n) x).target
      (chartAt (Ch15Chart n) x x))
    (hA : ∀ i ∈ S, PointwiseBidegree Ch15Wirtinger.mulI p q (basisForms i))
    (he : ∀ u : TangentSpace 𝓘(ℝ, Ch15Chart n) x,
      let C := Ch15Chart n
      let A := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C x) x
      A (J.endomorphism x u) = Ch15Wirtinger.mulI (A u)) :
    let C := Ch15Chart n
    let e := chartAt C x
    let dx := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e x
    let D := fun i => fderivWithin ℝ (b i) e.target (e x)
    let B₁ := ∑ i ∈ S, covectorWedge (ch14CotangentTen Ch15Wirtinger.mulI (D i)) (basisForms i)
    let B₂ := ∑ i ∈ S, covectorWedge (ch14CotangentZeroOne Ch15Wirtinger.mulI (D i)) (basisForms i)
    (ComplexForm.exteriorDerivative β x = (B₁ + B₂).compContinuousLinearMap dx) ∧
    PointwiseBidegree (E := C) (J.endomorphism x) (p+1) q (B₁.compContinuousLinearMap dx) ∧
    PointwiseBidegree (E := C) (J.endomorphism x) p (q+1) (B₂.compContinuousLinearMap dx) := by
  dsimp only
  let C := Ch15Chart n
  let e := chartAt C x
  let dx : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e x
  let D := fun i => fderivWithin ℝ (b i) e.target (e x)
  let B₁ := ∑ i ∈ S, covectorWedge (ch14CotangentTen Ch15Wirtinger.mulI (D i)) (basisForms i)
  let B₂ := ∑ i ∈ S, covectorWedge (ch14CotangentZeroOne Ch15Wirtinger.mulI (D i)) (basisForms i)
  obtain ⟨h₁, h₂⟩ := wirtingerWedgeSums_bidegrees S hpq D basisForms hA
  refine ⟨atlasExteriorDerivative_wirtingerCoefficientSum S β x b basisForms hrep hb,
    ⟨h₁.1, ?_⟩, ⟨h₂.1, ?_⟩⟩
  · exact pullback_slotEigen dx (J.endomorphism x) Ch15Wirtinger.mulI he B₁ _ h₁.2
  · exact pullback_slotEigen dx (J.endomorphism x) Ch15Wirtinger.mulI he B₂ _ h₂.2

end Center

#print axioms atlasWirtingerWedgeSums_bidegrees

end CannasHarness.Smooth.Ch15CoordinateExtDeriv

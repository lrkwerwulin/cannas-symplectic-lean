import CannasHarness.CodexAIGCUnnumbered15MixedWirtinger
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! §15.3, PDF95:b002–b003: uniqueness of the pointwise bidegree
decomposition and exact isolation of a pure chart component. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

private theorem slotAction_eval (J : E →L[ℝ] E) (A : E [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → E) :
    A.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) J v = slotAction J A v := by
  rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply, slotAction]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext t
  by_cases h : t = j
  · subst t
    simp
  · simp [Function.update_of_ne h]

/-- The existing sum-of-slots action is a genuine complex-linear
endomorphism of the space of continuous alternating forms. -/
def slotActionEnd (J : E →L[ℝ] E) : Module.End ℂ (E [⋀^Fin k]→L[ℝ] ℂ) where
  toFun A := A.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) J
  map_add' A B := by
    ext v
    change _ = (A.fderivCompContinuousLinearMap _ J) v + (B.fderivCompContinuousLinearMap _ J) v
    simp only [slotAction_eval, slotAction, ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib]
  map_smul' c A := by
    ext v
    change ((c • A).fderivCompContinuousLinearMap _ J) v = c • (A.fderivCompContinuousLinearMap _ J) v
    simp only [slotAction_eval, slotAction, ContinuousAlternatingMap.smul_apply, Finset.smul_sum]

@[simp] theorem slotActionEnd_apply (J : E →L[ℝ] E) (A : E [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → E) : (slotActionEnd J A) v = slotAction J A v :=
  slotAction_eval J A v

/-- Pointwise type agrees with membership of the literal operator's
eigenspace, including the zero form. -/
theorem pointwiseBidegree_iff_eigenspace (J : E →L[ℝ] E) (p q : ℕ)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) :
    PointwiseBidegree J p q A ↔ p+q=k ∧
      A ∈ (slotActionEnd J).eigenspace (Complex.I * ((p : ℂ)-(q : ℂ))) := by
  rw [PointwiseBidegree, Module.End.mem_eigenspace_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h v => ?_⟩
  · ext v
    simpa only [slotActionEnd_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using h v
  · simpa only [slotActionEnd_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
      congrArg (fun B : E [⋀^Fin k]→L[ℝ] ℂ => B v) h

private def bidegreeEigenvalue (k : ℕ) (r : Fin (k+1)) : ℂ :=
  Complex.I * ((r.val : ℂ) - ((k-r.val : ℕ) : ℂ))

private theorem bidegreeEigenvalue_injective (k : ℕ) :
    Function.Injective (bidegreeEigenvalue k) := by
  intro r s h
  have h' := congrArg Complex.im h
  simp only [bidegreeEigenvalue, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    Complex.sub_re, Complex.natCast_re, zero_add] at h'
  rw [Nat.cast_sub (Nat.le_of_lt_succ r.isLt), Nat.cast_sub (Nat.le_of_lt_succ s.isLt)] at h'
  apply Fin.ext
  have h'' : (r.val : ℝ) = (s.val : ℝ) := by linarith
  exact_mod_cast h''

/-- Any two sums of pointwise pure components with the same total
have identical components, by independent eigenspaces. -/
theorem pointwiseBidegree_sum_unique (J : E →L[ℝ] E)
    (A B : Fin (k+1) → E [⋀^Fin k]→L[ℝ] ℂ)
    (hA : ∀ r, PointwiseBidegree J r.val (k-r.val) (A r))
    (hB : ∀ r, PointwiseBidegree J r.val (k-r.val) (B r))
    (hsum : ∑ r, A r = ∑ r, B r) : A = B := by
  let P : Fin (k+1) → Submodule ℂ (E [⋀^Fin k]→L[ℝ] ℂ) :=
    fun r => (slotActionEnd J).eigenspace (bidegreeEigenvalue k r)
  have hP : iSupIndep P :=
    (Module.End.eigenspaces_iSupIndep (slotActionEnd J)).comp (bidegreeEigenvalue_injective k)
  funext r
  exact (iSupIndep_iff_finsetSum_eq_imp_eq P).mp hP Finset.univ A B
    (fun s _ => ⟨((pointwiseBidegree_iff_eigenspace J _ _ _).1 (hA s)).2,
                 ((pointwiseBidegree_iff_eigenspace J _ _ _).1 (hB s)).2⟩)
    hsum r (Finset.mem_univ r)

#print axioms slotActionEnd_apply
#print axioms pointwiseBidegree_iff_eigenspace
#print axioms pointwiseBidegree_sum_unique

end CannasHarness.Smooth.Ch15CoordinateExtDeriv

namespace CannasHarness.Smooth.Ch15WirtingerBasis

open Ch15CoordinateExtDeriv

variable {n k : ℕ}

/-- A pure form is exactly its matching chart component; every other
component in the specific V36 expansion vanishes. -/
theorem mixedComponent_eq_ite_of_bidegree {A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ}
    (p : Fin (k+1))
    (hA : PointwiseBidegree Ch15Wirtinger.mulI p.val (k-p.val) A)
    (r : Fin (k+1)) :
    mixedComponent A r = if r = p then A else 0 := by
  let B : Fin (k+1) → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ := fun r => if r = p then A else 0
  have hB (j : Fin (k+1)) :
      PointwiseBidegree Ch15Wirtinger.mulI j.val (k-j.val) (B j) := by
    unfold B
    split_ifs with h
    · simpa [h] using hA
    · refine ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt), fun v => ?_⟩
      simp [slotAction]
  have h := pointwiseBidegree_sum_unique Ch15Wirtinger.mulI
    (mixedComponent A) B (mixedComponent_bidegree A) hB
    (by rw [← mixedComponent_sum A]; simp [B])
  exact congrFun h r

/-- Pure chart component on a region, given the true pointwise type
on that region. In particular, it can be used by within-chart derivatives. -/
theorem mixedComponent_eqOn_of_bidegree
    {t : Set (Ch15Chart n)} {F : Ch15Chart n → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ}
    (p : Fin (k+1))
    (hF : ∀ y ∈ t, PointwiseBidegree Ch15Wirtinger.mulI p.val (k-p.val) (F y)) :
    EqOn (fun y => mixedComponent (F y) p) F t ∧
      ∀ r : Fin (k+1), r ≠ p → EqOn (fun y => mixedComponent (F y) r) (fun _ => 0) t := by
  exact ⟨fun y hy => by simpa using mixedComponent_eq_ite_of_bidegree p (hF y hy) p,
    fun r hr y hy => by simpa [hr] using mixedComponent_eq_ite_of_bidegree p (hF y hy) r⟩

#print axioms mixedComponent_eq_ite_of_bidegree
#print axioms mixedComponent_eqOn_of_bidegree

end CannasHarness.Smooth.Ch15WirtingerBasis

/-! Actual derivative for the single retained component in a chart. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold
open Set Set.powersetCard

namespace CannasHarness.Smooth.Ch15WirtingerBasis

open Ch15CoordinateExtDeriv

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

set_option maxHeartbeats 1200000 in
/-- The actual chart-centre exterior derivative of the retained smooth group
has only the two asserted types, with the two pieces realized by explicit wedges. -/
theorem exteriorDerivative_of_retainedMixedComponent
    (J : AlmostComplexStructure (Ch15Chart n) M)
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M)
    (r : Fin (k+1))
    (hr : EqOn (ComplexForm.inChart β x)
      (fun y => mixedComponent (ComplexForm.inChart β x y) r) (chartAt (Ch15Chart n) x).target)
    (he : ∀ u : TangentSpace 𝓘(ℝ, Ch15Chart n) x,
      let C := Ch15Chart n
      let D := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C x) x
      D (J.endomorphism x u) = Ch15Wirtinger.mulI (D u)) :
    ∃ A B : Ch15Chart n [⋀^Fin (k+1)]→L[ℝ] ℂ,
      ComplexForm.exteriorDerivative β x = A + B ∧
      PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) (r.val+1) (k-r.val) A ∧
      PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) r.val ((k-r.val)+1) B := by
  let C := Ch15Chart n
  let e := chartAt C x
  let S := (Finset.univ : Finset (MixedIndex n k)).filter (fun u => positiveSlotDegree u.2 = r)
  let b := fun (u : MixedIndex n k) y => mixedCoefficient (ComplexForm.inChart β x y) u
  have hrep : EqOn (ComplexForm.inChart β x)
      (fun y => ∑ u ∈ S, b u y • mixedShape u) e.target := hr
  have hx : e x ∈ e.target := e.map_source (mem_chart_source C x)
  have hb : ∀ u ∈ S, DifferentiableWithinAt ℝ (b u) e.target (e x) :=
    fun u _ => (contDiffOn_mixedCoefficient (hβ x) u).differentiableOn (by simp) _ hx
  have hp : r.val ≤ k := Nat.le_of_lt_succ r.isLt
  have hk : r.val + (k-r.val) = k := by omega
  have hA : ∀ u ∈ S, PointwiseBidegree Ch15Wirtinger.mulI r.val (k-r.val) (mixedShape u) := by
    intro u hu
    have hv : positiveSlotCount u.2 = r.val :=
      congrArg Fin.val (Finset.mem_filter.mp hu).2
    rw [← hv]
    exact mixedOrderedWedge_bidegree (fun j =>
      (finProdFinEquiv.symm (ofFinEmbEquiv.symm u.1 j)).2) u.2
  let dx : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e x
  let D := fun u => fderivWithin ℝ (b u) e.target (e x)
  let A := ∑ u ∈ S, covectorWedge (ch14CotangentTen Ch15Wirtinger.mulI (D u)) (mixedShape u)
  let B := ∑ u ∈ S, covectorWedge (ch14CotangentZeroOne Ch15Wirtinger.mulI (D u)) (mixedShape u)
  obtain ⟨h, h₁, h₂⟩ := atlasWirtingerWedgeSums_bidegrees S J β x hk b mixedShape hrep hb hA he
  refine ⟨A.compContinuousLinearMap dx, B.compContinuousLinearMap dx, ?_, h₁, h₂⟩
  rw [show ComplexForm.exteriorDerivative β x = (A + B).compContinuousLinearMap dx from h]
  ext v
  rfl

set_option maxHeartbeats 1200000 in
/-- Compatibility of the genuine forward coordinate differential forces
compatibility of the inverse differential along the whole chart target. -/
theorem inverseChartDifferential_intertwines
    (J : AlmostComplexStructure (Ch15Chart n) M) (x : M)
    (hf : ∀ z ∈ (chartAt (Ch15Chart n) x).source, ∀ v : Ch15Chart n,
      let C := Ch15Chart n
      let A := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C x) z
      A (J.endomorphism z v) = Ch15Wirtinger.mulI (A v))
    (y : Ch15Chart n) (hy : y ∈ (chartAt (Ch15Chart n) x).target) (u : Ch15Chart n) :
    let C := Ch15Chart n
    let e := (chartAt C x).symm
    let D := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e y
    D (Ch15Wirtinger.mulI u) = J.endomorphism (e y) (D u) := by
  let C := Ch15Chart n
  let e := chartAt C x
  let D : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e.symm y
  let A : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e (e.symm y)
  have ht : y ∈ (extChartAt 𝓘(ℝ, C) x).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
      modelWithCornersSelf_coe, range_id, inter_univ, id_eq] using hy
  have hd : D.comp A = ContinuousLinearMap.id ℝ C := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
      (I := 𝓘(ℝ, C)) (x := x) ht
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      mfderivWithin_univ] at h
    exact h
  have ha : A.comp D = ContinuousLinearMap.id ℝ C := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (I := 𝓘(ℝ, C)) (x := x) ht
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      mfderivWithin_univ] at h
    exact h
  have hl (v : C) : D (A v) = v := DFunLike.congr_fun hd v
  have hr (v : C) : A (D v) = v := DFunLike.congr_fun ha v
  change D (Ch15Wirtinger.mulI u) = J.endomorphism (e.symm y) (D u)
  apply Function.LeftInverse.injective hl
  rw [hr, show A (J.endomorphism (e.symm y) (D u)) =
    Ch15Wirtinger.mulI (A (D u)) from hf _ (e.map_target hy) _, hr]

#print axioms inverseChartDifferential_intertwines

set_option maxHeartbeats 1200000 in
/-- Pure type on the manifold pulls into the true chart everywhere its
inverse differential intertwines the two complex structures. -/
theorem inChart_pointwiseBidegree_of_inverseCompatibility
    (J : AlmostComplexStructure (Ch15Chart n) M)
    (β : ComplexForm (Ch15Chart n) M k) (x : M) (r : Fin (k+1))
    (hβ : ComplexForm.HasBidegree J r.val (k-r.val) β)
    (hinv : ∀ y ∈ (chartAt (Ch15Chart n) x).target, ∀ u : Ch15Chart n,
      let C := Ch15Chart n
      let e := (chartAt C x).symm
      let D := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e y
      D (Ch15Wirtinger.mulI u) = J.endomorphism (e y) (D u)) :
    ∀ y ∈ (chartAt (Ch15Chart n) x).target,
      PointwiseBidegree Ch15Wirtinger.mulI r.val (k-r.val) (ComplexForm.inChart β x y) := by
  intro y hy
  let C := Ch15Chart n
  let e := (chartAt C x).symm
  let D : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e y
  have h := (hasBidegree_iff_pointwise J r.val (k-r.val) β).mp hβ
  refine ⟨h.1, ?_⟩
  exact pullback_slotEigen D Ch15Wirtinger.mulI (J.endomorphism (e y)) (hinv y hy)
    (β (e y)) _ (h.2 (e y)).2

#print axioms inChart_pointwiseBidegree_of_inverseCompatibility
#print axioms exteriorDerivative_of_retainedMixedComponent

end CannasHarness.Smooth.Ch15WirtingerBasis

namespace CannasHarness.Smooth.Ch15WirtingerBasis

open scoped BigOperators ContDiff Manifold
open Ch15CoordinateExtDeriv

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

set_option maxHeartbeats 1200000 in
/-- A smooth pure-type manifold form has only the two asserted types in
its actual exterior derivative at a chosen chart centre. Compatibility
is assumed throughout the chart, not merely at the centre. -/
theorem exteriorDerivative_pure_bidegrees_at_compatibleChart
    (J : AlmostComplexStructure (Ch15Chart n) M)
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M)
    (r : Fin (k+1)) (hpure : ComplexForm.HasBidegree J r.val (k-r.val) β)
    (hf : ∀ z ∈ (chartAt (Ch15Chart n) x).source, ∀ v : Ch15Chart n,
      let C := Ch15Chart n
      let A := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C x) z
      A (J.endomorphism z v) = Ch15Wirtinger.mulI (A v)) :
    ∃ A B : Ch15Chart n [⋀^Fin (k+1)]→L[ℝ] ℂ,
      ComplexForm.exteriorDerivative β x = A + B ∧
      PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) (r.val+1) (k-r.val) A ∧
      PointwiseBidegree (E := Ch15Chart n) (J.endomorphism x) r.val ((k-r.val)+1) B := by
  have hinv := inverseChartDifferential_intertwines J x hf
  have htype := inChart_pointwiseBidegree_of_inverseCompatibility J β x r hpure hinv
  have hr := (mixedComponent_eqOn_of_bidegree r htype).1.symm
  exact exteriorDerivative_of_retainedMixedComponent J β hβ x r hr
    (hf x (mem_chart_source (Ch15Chart n) x))

#print axioms exteriorDerivative_pure_bidegrees_at_compatibleChart

end CannasHarness.Smooth.Ch15WirtingerBasis

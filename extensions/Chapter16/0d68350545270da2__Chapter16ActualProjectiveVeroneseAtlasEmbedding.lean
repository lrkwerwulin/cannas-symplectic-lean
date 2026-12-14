import CannasHarness.Chapter16ActualProjectiveVeroneseConic
import CannasHarness.Chapter16ActualComplexLinearProjectiveAutomorphism

/-! The two genuine normalized pivot charts give polynomial graphs and
explicit local inverses for the same actual Veronese map. Thus the map is
a closed holomorphic embedding, not merely a homogeneous set bijection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveVeronese
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas Ch16ProjectiveLinearHyperplane Ch16HW12Log
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel

def veroneseSourcePivot : Bool → Fin 2
  | false => 0
  | true => 1

def veroneseTargetPivot : Bool → Fin 3
  | false => 0
  | true => 2

def veroneseLinearIndex : Bool → Fin 2
  | false => 0
  | true => 1

def veroneseSquareIndex : Bool → Fin 2
  | false => 1
  | true => 0

def veroneseAffine (b : Bool) (z : V 1) : V 2 :=
  if b then ![(z 0)^2, veroneseWeight * z 0]
    else ![veroneseWeight * z 0,(z 0)^2]

theorem veroneseAffine_linear (b : Bool) (z : V 1) :
    veroneseAffine b z (veroneseLinearIndex b) = veroneseWeight * z 0 := by
  cases b <;> rfl

theorem veroneseAffine_square (b : Bool) (z : V 1) :
    veroneseAffine b z (veroneseSquareIndex b) = (z 0)^2 := by
  cases b <;> rfl

def veroneseAffineExtract (b : Bool) (w : V 2) : V 1 :=
  fun _ => w (veroneseLinearIndex b) / veroneseWeight

theorem veroneseAffineExtract_continuous (b : Bool) : Continuous (veroneseAffineExtract b) := by
  apply continuous_pi
  intro _
  exact (continuous_apply (veroneseLinearIndex b)).div_const _

theorem veroneseAffineExtract_leftInverse (b : Bool) :
    LeftInverse (veroneseAffineExtract b) (veroneseAffine b) := by
  intro z
  funext k
  have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
  subst k
  change veroneseAffine b z (veroneseLinearIndex b) / veroneseWeight = z 0
  rw [veroneseAffine_linear,mul_comm, mul_div_cancel_right₀ _ veroneseWeight_ne_zero]

theorem veroneseAffine_injective (b : Bool) : Injective (veroneseAffine b) :=
  (veroneseAffineExtract_leftInverse b).injective

theorem veroneseAffine_analytic (b : Bool) : ContDiff ℂ ω (veroneseAffine b) := by
  have ho : ContDiff ℂ ω (actualProjectiveComplexCoordinate (0 : Fin 1) : V 1 → ℂ) :=
    (actualProjectiveComplexCoordinate (0 : Fin 1)).contDiff
  have h₁ : ContDiff ℂ ω (fun x : V 1 => veroneseWeight * x 0) := contDiff_const.mul ho
  have h₂ : ContDiff ℂ ω (fun x : V 1 => (x 0)^2) := ho.pow 2
  apply contDiff_pi.mpr
  intro j
  cases b <;> fin_cases j
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

theorem veroneseSourcePivot_covers (q : Q 1) :
    ∃ b : Bool, q ∈ (ordinaryStdChart (veroneseSourcePivot b)).source := by
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  fin_cases i
  · exact ⟨false,hi⟩
  · exact ⟨true,hi⟩

theorem veronese_pivot_source_iff (b : Bool) (q : Q 1) :
    actualProjectiveVeronese q ∈ (ordinaryStdChart (veroneseTargetPivot b)).source ↔
      q ∈ (ordinaryStdChart (veroneseSourcePivot b)).source := by
  refine Quotient.inductionOn q (fun z => ?_)
  change actualProjectiveVeronese (complexQuotientMk (ordinaryWeights 2) z) ∈
      (ordinaryStdChart (veroneseTargetPivot b)).source ↔
    complexQuotientMk (ordinaryWeights 2) z ∈ (ordinaryStdChart (veroneseSourcePivot b)).source
  rw [actualProjectiveVeronese_mk,ordinaryStdChart_source,ordinaryStdChart_source,
    mem_coordinatePatch_mk_iff,mem_coordinatePatch_mk_iff]
  cases b
  · change z.val 0 ^ 2 ≠ 0 ↔ z.val 0 ≠ 0
    exact not_congr sq_eq_zero_iff
  · change z.val 1 ^ 2 ≠ 0 ↔ z.val 1 ≠ 0
    exact not_congr sq_eq_zero_iff

theorem conic_normalizedSourceVector (b : Bool) (z : V 1) :
    (ordinaryProjectiveNormalizedRep (veroneseSourcePivot b) z).val =
      if b then ![z 0,1] else ![1,z 0] := by
  funext j
  cases b <;> fin_cases j
  · exact ordinaryProjectiveNormalizedRep_pivot (0 : Fin 2) z
  · exact ordinaryProjectiveNormalizedRep_transverse (0 : Fin 2) z 0
  · exact ordinaryProjectiveNormalizedRep_transverse (1 : Fin 2) z 0
  · exact ordinaryProjectiveNormalizedRep_pivot (1 : Fin 2) z

theorem conic_normalizedMappedVector (b : Bool) (z : V 1) :
    (actualVeroneseNonzero (ordinaryProjectiveNormalizedRep (veroneseSourcePivot b) z)).val =
      if b then ![(z 0)^2,veroneseWeight*z 0,1] else ![1,veroneseWeight*z 0,(z 0)^2] := by
  change actualVeroneseHomogeneous (ordinaryProjectiveNormalizedRep (veroneseSourcePivot b) z).val = _
  rw [conic_normalizedSourceVector]
  cases b
  · funext j
    fin_cases j
    · exact one_pow 2
    · change veroneseWeight * 1 * z 0 = veroneseWeight * z 0
      rw [mul_one]
    · rfl
  · funext j
    fin_cases j
    · rfl
    · change veroneseWeight * z 0 * 1 = veroneseWeight * z 0
      rw [mul_one]
    · exact one_pow 2

theorem actualProjectiveVeronese_chartInverse (b : Bool) :
    actualProjectiveVeronese ∘ ((ordinaryStdChart (veroneseSourcePivot b)).symm : V 1 → Q 1) =
      ((ordinaryStdChart (veroneseTargetPivot b)).symm : V 2 → Q 2) ∘ veroneseAffine b := by
  funext z
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  let q := e.symm z
  have hz : z ∈ e.target := by
    change z ∈ (ordinaryStdChart (veroneseSourcePivot b)).target
    rw [ordinaryStdChart_target]
    exact mem_univ _
  have hq := (veronese_pivot_source_iff b q).mpr (e.map_target hz)
  have h : E (actualProjectiveVeronese q) = veroneseAffine b z := by
    have hw : (actualVeroneseNonzero (ordinaryProjectiveNormalizedRep
        (veroneseSourcePivot b) z)).val (veroneseTargetPivot b) ≠ 0 := by
      rw [conic_normalizedMappedVector]
      cases b <;> exact one_ne_zero
    change ordinaryStdChart (veroneseTargetPivot b)
      (actualProjectiveVeronese ((ordinaryStdChart (veroneseSourcePivot b)).symm z)) = _
    rw [ordinaryProjectiveNormalizedRep_mk,actualProjectiveVeronese_mk]
    funext k
    rw [ordinaryStdChart_mk _ _ hw]
    rw [conic_normalizedMappedVector]
    cases b <;> fin_cases k
    · exact div_one _
    · exact div_one _
    · exact div_one _
    · exact div_one _
  change actualProjectiveVeronese q = E.symm (veroneseAffine b z)
  rw [← h,E.left_inv hq]

theorem actualProjectiveVeronese_chart (b : Bool) (q : Q 1)
    (hq : q ∈ (ordinaryStdChart (veroneseSourcePivot b)).source) :
    ordinaryStdChart (veroneseTargetPivot b) (actualProjectiveVeronese q) =
      veroneseAffine b (ordinaryStdChart (veroneseSourcePivot b) q) := by
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  have H := congrFun (actualProjectiveVeronese_chartInverse b) (e q)
  change actualProjectiveVeronese (e.symm (e q)) = E.symm (veroneseAffine b (e q)) at H
  rw [e.left_inv hq] at H
  have hh : veroneseAffine b (e q) ∈ E.target := by
    change _ ∈ (ordinaryStdChart (veroneseTargetPivot b)).target
    rw [ordinaryStdChart_target]
    exact mem_univ _
  change E (actualProjectiveVeronese q) = veroneseAffine b (e q)
  rw [H,E.right_inv hh]

theorem actualProjectiveVeronese_injective : Injective actualProjectiveVeronese := by
  intro p q he
  obtain ⟨b,hp⟩ := veroneseSourcePivot_covers p
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  have hq : q ∈ e.source := (veronese_pivot_source_iff b q).mp
    (he ▸ (veronese_pivot_source_iff b p).mpr hp)
  have he₂ : veroneseAffine b (e p) = veroneseAffine b (e q) :=
    (actualProjectiveVeronese_chart b p hp).symm.trans
      ((congrArg E he).trans (actualProjectiveVeronese_chart b q hq))
  exact e.injOn hp hq (veroneseAffine_injective b he₂)

def actualProjectiveVeroneseHomeomorph : Q 1 ≃ₜ range actualProjectiveVeronese where
  toEquiv := Equiv.ofInjective actualProjectiveVeronese actualProjectiveVeronese_injective
  continuous_toFun := actualProjectiveVeronese_continuous.subtype_mk _
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let g := (Equiv.ofInjective actualProjectiveVeronese actualProjectiveVeronese_injective).symm
    change ContinuousAt g y
    have hg (t : range actualProjectiveVeronese) : actualProjectiveVeronese (g t) = t.val :=
      Equiv.apply_ofInjective_symm actualProjectiveVeronese_injective t
    obtain ⟨b,hb⟩ := veroneseSourcePivot_covers (g y)
    let e := ordinaryStdChart (veroneseSourcePivot b)
    let E := ordinaryStdChart (veroneseTargetPivot b)
    have hy : y.val ∈ E.source := by
      rw [← hg y]
      exact (veronese_pivot_source_iff b (g y)).mpr hb
    have h₁ : ContinuousAt (fun t : range actualProjectiveVeronese => E t.val) y :=
      (E.continuousAt hy).comp' continuous_subtype_val.continuousAt
    have h₂ : ContinuousAt (fun t : range actualProjectiveVeronese => veroneseAffineExtract b (E t.val)) y :=
      (veroneseAffineExtract_continuous b).continuousAt.comp' h₁
    have ht : veroneseAffineExtract b (E y.val) ∈ e.target := by
      change _ ∈ (ordinaryStdChart (veroneseSourcePivot b)).target
      rw [ordinaryStdChart_target]
      exact mem_univ _
    have hloc : ContinuousAt (fun t : range actualProjectiveVeronese =>
        e.symm (veroneseAffineExtract b (E t.val))) y :=
      ContinuousAt.comp' (f := fun t : range actualProjectiveVeronese =>
        veroneseAffineExtract b (E t.val)) (e.continuousAt_symm ht) h₂
    apply hloc.congr_of_eventuallyEq
    filter_upwards [(E.open_source.preimage (continuous_subtype_val :
      Continuous (Subtype.val : range actualProjectiveVeronese → Q 2))).mem_nhds hy] with t hts
    change t.val ∈ E.source at hts
    rw [← hg t] at hts
    have hh := (veronese_pivot_source_iff b (g t)).mp hts
    change g t = e.symm (veroneseAffineExtract b (E t.val))
    rw [← hg t,actualProjectiveVeronese_chart b (g t) hh,
      veroneseAffineExtract_leftInverse,e.left_inv hh]

theorem actualProjectiveVeronese_isClosedEmbedding : IsClosedEmbedding actualProjectiveVeronese := by
  refine ⟨?_,?_⟩
  · exact (IsEmbedding.subtypeVal (p := fun x => x ∈ range actualProjectiveVeronese)).comp
      actualProjectiveVeroneseHomeomorph.isEmbedding
  · rw [actualProjectiveVeronese_range]
    exact actualProjectiveConic_closed

@[reducible] local instance instVeroneseProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n
local notation "IC" => fun n : ℕ => 𝓘(ℂ,V n)
local notation "IR" => fun n : ℕ => 𝓘(ℝ,V n)
local instance (n : ℕ) : IsManifold (IC n) ω (Q n) := actualOrdinaryProjective_isManifold n
local instance (n : ℕ) : IsManifold (IR (n+1)) ∞ (Q (n+1)) := hw12Projective_same_atlas_isManifold_real n

theorem actualProjectiveVeronese_localExpr (b : Bool) (q : Q 1)
    (hq : q ∈ (ordinaryStdChart (veroneseSourcePivot b)).source) :
    actualProjectiveVeronese =ᶠ[𝓝 q] fun p => (ordinaryStdChart (veroneseTargetPivot b)).symm
      (veroneseAffine b (ordinaryStdChart (veroneseSourcePivot b) p)) := by
  filter_upwards [(ordinaryStdChart (veroneseSourcePivot b)).open_source.mem_nhds hq] with p hp
  have ht := congrFun (actualProjectiveVeronese_chartInverse b) (ordinaryStdChart (veroneseSourcePivot b) p)
  change actualProjectiveVeronese ((ordinaryStdChart (veroneseSourcePivot b)).symm
    (ordinaryStdChart (veroneseSourcePivot b) p)) = _ at ht
  rw [(ordinaryStdChart (veroneseSourcePivot b)).left_inv hp] at ht
  exact ht

theorem actualProjectiveVeronese_analytic :
    ContMDiff (IC 1) (IC 2) ω actualProjectiveVeronese := by
  intro q
  obtain ⟨b,hb⟩ := veroneseSourcePivot_covers q
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  have he : e ∈ maximalAtlas (IC 1) ω (Q 1) := subset_maximalAtlas (mem_range_self _)
  have hE : E ∈ maximalAtlas (IC 2) ω (Q 2) := subset_maximalAtlas (mem_range_self _)
  have ht : veroneseAffine b (e q) ∈ E.target := by
    change _ ∈ (ordinaryStdChart (veroneseTargetPivot b)).target
    rw [ordinaryStdChart_target]
    exact mem_univ _
  exact ((contMDiffAt_symm_of_mem_maximalAtlas hE ht).comp q
    (((veroneseAffine_analytic b).contMDiff (e q)).comp q
      (contMDiffAt_of_mem_maximalAtlas he hb))).congr_of_eventuallyEq
    (actualProjectiveVeronese_localExpr b q hb)

theorem veroneseAffine_real_smooth (b : Bool) : ContDiff ℝ ∞ (veroneseAffine b) :=
  ((veroneseAffine_analytic b).of_le le_top).restrict_scalars ℝ

theorem actualProjectiveVeronese_real_smooth :
    ContMDiff (IR 1) (IR 2) ∞ actualProjectiveVeronese := by
  intro q
  obtain ⟨b,hb⟩ := veroneseSourcePivot_covers q
  let e := ordinaryStdChart (veroneseSourcePivot b)
  have he : e ∈ maximalAtlas (IR 1) ∞ (Q 1) := subset_maximalAtlas (mem_range_self _)
  have hE := (hw12ActualProjectivePivot_inverse_contMDiff (veroneseTargetPivot b)).contMDiffAt
    (x := veroneseAffine b (e q))
  exact (hE.comp q (((veroneseAffine_real_smooth b).contMDiff (e q)).comp q
    (contMDiffAt_of_mem_maximalAtlas he hb))).congr_of_eventuallyEq
    (actualProjectiveVeronese_localExpr b q hb)

#print axioms veroneseAffineExtract_leftInverse
#print axioms veroneseAffine_analytic
#print axioms veronese_pivot_source_iff
#print axioms actualProjectiveVeronese_chartInverse
#print axioms actualProjectiveVeronese_chart
#print axioms actualProjectiveVeronese_injective
#print axioms actualProjectiveVeronese_isClosedEmbedding
#print axioms actualProjectiveVeronese_analytic
#print axioms actualProjectiveVeronese_real_smooth
end CannasHarness.Ch16ProjectiveVeronese

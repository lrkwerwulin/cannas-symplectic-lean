import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplane
import CannasHarness.Chapter16ActualProjectiveInverseTangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The literal coordinate hyperplane is a genuine embedded analytic
submanifold: closed embedding, local slice, actual holomorphic map,
and its exact real manifold tangent on the same affine charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1160000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveHyperplane
open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas Ch16HW12Log

variable {d : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "F" => actualProjectiveCoordinateHyperplane
local notation "IC" => fun d : ℕ => 𝓘(ℂ,V d)
local notation "IR" => fun d : ℕ => 𝓘(ℝ,V d)

/-- In each ambient higher-pivot chart the actual range is exactly the
linear slice on its full chart target, including chart inverse. -/
theorem actualProjectiveCoordinateHyperplane_ambient_chart_range (i : Fin (d+1)) :
    ordinaryStdChart i.succ '' (range (F d) ∩ (ordinaryStdChart i.succ).source) =
      {z : V (d+1) | z 0 = 0} := by
  rw [← coordinateZeroInsert_range]
  ext z
  constructor
  · rintro ⟨_,⟨⟨q,rfl⟩,hq⟩,rfl⟩
    refine ⟨ordinaryStdChart i q,?_⟩
    exact (actualProjectiveCoordinateHyperplane_chart i q
      ((actualProjectiveCoordinateHyperplane_source_iff i q).mp hq)).symm
  · rintro ⟨u,rfl⟩
    have hu : u ∈ (ordinaryStdChart i).target := by rw [ordinaryStdChart_target]; exact mem_univ _
    let q := (ordinaryStdChart i).symm u
    have hq : q ∈ (ordinaryStdChart i).source := (ordinaryStdChart i).map_target hu
    refine ⟨F d q,⟨⟨q,rfl⟩,(actualProjectiveCoordinateHyperplane_source_iff i q).mpr hq⟩,?_⟩
    rw [actualProjectiveCoordinateHyperplane_chart i q hq, (ordinaryStdChart i).right_inv hu]

/-- The topology on the original hyperplane is the actual subspace topology,
as the inverse is represented locally by dropping the leading coordinate. -/
def actualProjectiveCoordinateHyperplaneHomeomorph (d : ℕ) : Q d ≃ₜ range (F d) where
  toEquiv := Equiv.ofInjective (F d) (actualProjectiveCoordinateHyperplane_injective d)
  continuous_toFun := by
    exact (actualProjectiveCoordinateHyperplane_continuous d).subtype_mk _
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let g := (Equiv.ofInjective (F d) (actualProjectiveCoordinateHyperplane_injective d)).symm
    change ContinuousAt g y
    have hg (t : range (F d)) : F d (g t) = t.val :=
      Equiv.apply_ofInjective_symm (actualProjectiveCoordinateHyperplane_injective d) t
    obtain ⟨i,hi⟩ := ordinaryStdChart_covers (g y)
    have hy : y.val ∈ (ordinaryStdChart i.succ).source := by
      rw [← hg y]
      exact (actualProjectiveCoordinateHyperplane_source_iff i (g y)).mpr hi
    have h₁ : ContinuousAt (fun t : range (F d) => ordinaryStdChart i.succ t.val) y :=
      (ordinaryStdChart i.succ).continuousAt hy |>.comp' continuous_subtype_val.continuousAt
    have h₂ : ContinuousAt (fun t : range (F d) =>
        coordinateDropFirst d (ordinaryStdChart i.succ t.val)) y :=
      (coordinateDropFirst d).continuous.continuousAt.comp' h₁
    have ht : coordinateDropFirst d (ordinaryStdChart i.succ y.val) ∈
      (ordinaryStdChart i).target := by rw [ordinaryStdChart_target]; exact mem_univ _
    have hloc : ContinuousAt (fun t : range (F d) =>
        (ordinaryStdChart i).symm (coordinateDropFirst d (ordinaryStdChart i.succ t.val))) y :=
      ContinuousAt.comp' (f := fun t : range (F d) =>
        coordinateDropFirst d (ordinaryStdChart i.succ t.val))
        ((ordinaryStdChart i).continuousAt_symm ht) h₂
    apply hloc.congr_of_eventuallyEq
    filter_upwards [((ordinaryStdChart i.succ).open_source.preimage
      (continuous_subtype_val : Continuous (Subtype.val : range (F d) → Q (d+1)))).mem_nhds hy]
      with t hts
    change t.val ∈ (ordinaryStdChart i.succ).source at hts
    rw [← hg t] at hts
    have hb := (actualProjectiveCoordinateHyperplane_source_iff i (g t)).mp hts
    change g t = (ordinaryStdChart i).symm (coordinateDropFirst d (ordinaryStdChart i.succ t.val))
    rw [← hg t, actualProjectiveCoordinateHyperplane_chart i (g t) hb,
      coordinateDropFirst_zeroInsert,(ordinaryStdChart i).left_inv hb]

theorem actualProjectiveCoordinateHyperplane_isClosedEmbedding (d : ℕ) :
    IsClosedEmbedding (F d) := by
  refine ⟨?_,actualProjectiveCoordinateHyperplane_isClosed_range d⟩
  exact (IsEmbedding.subtypeVal (p := fun x => x ∈ range (F d))).comp
    (actualProjectiveCoordinateHyperplaneHomeomorph d).isEmbedding

/-- Same neighborhood expression used for the two genuine scalar manifold structures. -/
theorem actualProjectiveCoordinateHyperplane_localExpr (i : Fin (d+1)) (q : Q d)
    (hq : q ∈ (ordinaryStdChart i).source) :
    F d =ᶠ[𝓝 q] fun p => (ordinaryStdChart i.succ).symm
      (coordinateZeroInsert d (ordinaryStdChart i p)) := by
  filter_upwards [(ordinaryStdChart i).open_source.mem_nhds hq] with p hp
  have H := congrFun (actualProjectiveCoordinateHyperplane_chartInverse i)
    (ordinaryStdChart i p)
  change F d ((ordinaryStdChart i).symm (ordinaryStdChart i p)) = _
    at H
  rw [(ordinaryStdChart i).left_inv hp] at H
  exact H

@[reducible] local instance instHyperplaneProjectiveCharts (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n

local instance (n : ℕ) : IsManifold (IC n) ω (Q n) :=
  actualOrdinaryProjective_isManifold n

local instance (n : ℕ) : IsManifold (IR (n+1)) ∞ (Q (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

theorem actualProjectiveCoordinateHyperplane_analytic (d : ℕ) :
    ContMDiff (IC d) (IC (d+1)) ω (F d) := by
  intro q
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  let e := ordinaryStdChart i
  let E := ordinaryStdChart i.succ
  have he : e ∈ maximalAtlas (IC d) ω (Q d) := subset_maximalAtlas (mem_range_self i)
  have hE : E ∈ maximalAtlas (IC (d+1)) ω (Q (d+1)) :=
    subset_maximalAtlas (mem_range_self i.succ)
  have hb := contMDiffAt_of_mem_maximalAtlas he hi
  have hm : ContMDiff (IC d) (IC (d+1)) ω (coordinateZeroInsert d : V d → V (d+1)) :=
    (coordinateZeroInsert d).contDiff.contMDiff
  have ht : coordinateZeroInsert d (e q) ∈ E.target := by
    change _ ∈ (ordinaryStdChart i.succ).target
    rw [ordinaryStdChart_target]
    exact mem_univ _
  exact ((contMDiffAt_symm_of_mem_maximalAtlas hE ht).comp q
    ((hm (e q)).comp q hb)).congr_of_eventuallyEq
    (actualProjectiveCoordinateHyperplane_localExpr i q hi)

theorem actualProjectiveCoordinateHyperplane_real_smooth (d : ℕ) :
    ContMDiff (IR (d+1)) (IR (d+1+1)) ∞ (F (d+1)) := by
  intro q
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  let e := ordinaryStdChart i
  let E := ordinaryStdChart i.succ
  have he : e ∈ maximalAtlas (IR (d+1)) ∞ (Q (d+1)) := subset_maximalAtlas (mem_range_self i)
  have hb := contMDiffAt_of_mem_maximalAtlas he hi
  have ht : ContMDiff (IR (d+1+1)) (IR (d+1+1)) ∞ (E.symm : V (d+1+1) → Q (d+1+1)) :=
    hw12ActualProjectivePivot_inverse_contMDiff i.succ
  let L : V (d+1) →L[ℝ] V (d+1+1) := (coordinateZeroInsert (d+1)).restrictScalars ℝ
  have hm : ContMDiff (IR (d+1)) (IR (d+1+1)) ∞ (L : V (d+1) → V (d+1+1)) :=
    L.contDiff.contMDiff
  exact ((ht (L (e q))).comp q ((hm (e q)).comp q hb)).congr_of_eventuallyEq
    (actualProjectiveCoordinateHyperplane_localExpr i q hi)

theorem actualProjectiveCoordinateHyperplane_mfderiv_chartInverse
    (i : Fin (d+1+1)) (z : V (d+1)) :
    let e := ordinaryStdChart i
    let E := ordinaryStdChart i.succ
    let L : V (d+1) →L[ℝ] V (d+1+1) := (coordinateZeroInsert (d+1)).restrictScalars ℝ
    (mfderiv (IR (d+1)) (IR (d+1+1)) (F (d+1)) (e.symm z)).comp
        (mfderiv (IR (d+1)) (IR (d+1)) (e.symm : V (d+1) → Q (d+1)) z) =
      (mfderiv (IR (d+1+1)) (IR (d+1+1)) (E.symm : V (d+1+1) → Q (d+1+1)) (L z)).comp L := by
  let e := ordinaryStdChart i
  let E := ordinaryStdChart i.succ
  let L : V (d+1) →L[ℝ] V (d+1+1) := (coordinateZeroInsert (d+1)).restrictScalars ℝ
  have h₁ := (hw12ActualProjectivePivot_inverse_contMDiff i).mdifferentiable (by simp) z
  have h₂ := (hw12ActualProjectivePivot_inverse_contMDiff i.succ).mdifferentiable (by simp) (L z)
  have hF := (actualProjectiveCoordinateHyperplane_real_smooth d).mdifferentiable (by simp) (e.symm z)
  have hL : HasMFDerivAt (IR (d+1)) (IR (d+1+1)) (L : V (d+1) → V (d+1+1)) z L :=
    L.hasFDerivAt.hasMFDerivAt
  let A : V (d+1) →L[ℝ] V (d+1) := mfderiv (IR (d+1)) (IR (d+1)) (e.symm : V (d+1) → Q (d+1)) z
  let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv (IR (d+1)) (IR (d+1+1)) (F (d+1)) (e.symm z)
  let B : V (d+1+1) →L[ℝ] V (d+1+1) :=
    mfderiv (IR (d+1+1)) (IR (d+1+1)) (E.symm : V (d+1+1) → Q (d+1+1)) (L z)
  change D.comp A = B.comp L
  let der (g : V (d+1) → Q (d+1+1)) : V (d+1) →L[ℝ] V (d+1+1) :=
    mfderiv (IR (d+1)) (IR (d+1+1)) g z
  have hleft : der (F (d+1) ∘ (e.symm : V (d+1) → Q (d+1))) = D.comp A :=
    mfderiv_comp z hF h₁
  have hright : der ((E.symm : V (d+1+1) → Q (d+1+1)) ∘ L) =
      B.comp (mfderiv (IR (d+1)) (IR (d+1+1)) (L : V (d+1) → V (d+1+1)) z) :=
    mfderiv_comp z h₂ hL.mdifferentiableAt
  exact hleft.symm.trans ((congrArg der (actualProjectiveCoordinateHyperplane_chartInverse i)).trans
    (hright.trans (congrArg (fun M : V (d+1) →L[ℝ] V (d+1+1) => B.comp M) hL.mfderiv)))

#print axioms actualProjectiveCoordinateHyperplane_ambient_chart_range
#print axioms actualProjectiveCoordinateHyperplaneHomeomorph
#print axioms actualProjectiveCoordinateHyperplane_isClosedEmbedding
#print axioms actualProjectiveCoordinateHyperplane_localExpr
#print axioms actualProjectiveCoordinateHyperplane_analytic
#print axioms actualProjectiveCoordinateHyperplane_real_smooth
#print axioms actualProjectiveCoordinateHyperplane_mfderiv_chartInverse

end CannasHarness.Ch16ProjectiveHyperplane

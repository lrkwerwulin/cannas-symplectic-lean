import CannasHarness.Chapter27ActualHW21SymplecticMusical
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# A seed metric on the actual compact manifold by a finite chart cover

Finite compact subcovers suffice for the original exercise. No
historical exhaustion construction or preassigned global metric
is used. Every term is an actual chart metric cut off by a smooth bump.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle Filter Topology
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One ordinary Euclidean bilinear form on the given model space,
written in a single arbitrary finite real basis. -/
def hw21ModelBilin : LinearMap.BilinForm ℝ E :=
  let b := Module.finBasis ℝ E
  ∑ i, (b.coord i).smulRight (b.coord i)

theorem hw21ModelBilin_eval (u v : E) :
    hw21ModelBilin u v = ∑ i, (Module.finBasis ℝ E).coord i u * (Module.finBasis ℝ E).coord i v := by
  simp only [hw21ModelBilin,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem hw21ModelBilin_symmetric (u v : E) : hw21ModelBilin u v = hw21ModelBilin v u := by
  simp_rw [hw21ModelBilin_eval]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem hw21ModelBilin_positive {u : E} (hu : u ≠ 0) : 0 < hw21ModelBilin u u := by
  classical
  let b := Module.finBasis ℝ E
  have h : ∃ i, b.coord i u ≠ 0 := by
    by_contra! hz
    apply hu
    apply b.ext_elem
    intro i
    have hi := hz i
    rw [Module.Basis.coord_apply] at hi
    simpa only [map_zero,Finsupp.zero_apply] using hi
  obtain ⟨i,hi⟩ := h
  rw [hw21ModelBilin_eval]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (b.coord j u))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem hw21ModelBilin_nonneg (u : E) : 0 ≤ hw21ModelBilin u u := by
  by_cases h : u = 0
  · simp [h]
  · exact (hw21ModelBilin_positive h).le

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private def hw21TrivMap (p q : M) : Op E :=
  (trivializationAt E (TangentSpace IM) p).continuousLinearMapAt ℝ q

/-- Actual smooth chart contribution, multiplied by the true cutoff. -/
def hw21BumpMetricTerm (p : M) (b : SmoothBumpFunction IM p) (q : M) :
    LinearMap.BilinForm ℝ E :=
  b q • hw21ModelBilin.comp (hw21TrivMap p q).toLinearMap (hw21TrivMap p q).toLinearMap

omit [T2Space M] in
theorem hw21BumpMetricTerm_eval (p : M) (b : SmoothBumpFunction IM p) (q : M) (u v : E) :
    hw21BumpMetricTerm p b q u v = b q * hw21ModelBilin (hw21TrivMap p q u) (hw21TrivMap p q v) := rfl

omit [T2Space M] in
theorem hw21BumpMetricTerm_positive (p : M) (b : SmoothBumpFunction IM p) {q : M}
    (hb : tsupport (b : M → ℝ) ⊆ (chartAt E p).source) (hq : 0 < b q) {u : E} (hu : u ≠ 0) :
    0 < hw21BumpMetricTerm p b q u u := by
  let e := trivializationAt E (TangentSpace IM) p
  have hp : q ∈ e.baseSet := by
    change q ∈ (chartAt E p).source
    exact hb (subset_closure (show q ∈ support (b : M → ℝ) from hq.ne'))
  have hv : hw21TrivMap p q u ≠ 0 := by
    intro h
    have heq := e.symmL_continuousLinearMapAt (R := ℝ) hp (show TangentSpace IM q from u)
    change (e.symmL ℝ q) (hw21TrivMap p q u) = u at heq
    rw [h,map_zero] at heq
    exact hu heq.symm
  rw [hw21BumpMetricTerm_eval]
  exact mul_pos hq (hw21ModelBilin_positive hv)

/-- The global vector-field test is smooth across the boundary of
the chart because the original compact support lies inside it. -/
theorem hw21BumpMetricTerm_smooth (p : M) (b : SmoothBumpFunction IM p)
    (hb : tsupport (b : M → ℝ) ⊆ (chartAt E p).source) (X : SmoothVectorField E M) :
    ContMDiff IM IR ∞ (fun q => hw21BumpMetricTerm p b q (X.atPoint q) (X.atPoint q)) := by
  let U := (chartAt E p).source
  let e := trivializationAt E (TangentSpace IM) p
  let f : M → E := fun q => hw21TrivMap p q (X.atPoint q)
  have hf : ContMDiffOn IM IM ∞ f U := by
    have h₀ := (e.contMDiffOn_section_baseSet_iff (IB := IM) (n := ∞)).mp
      (show ContMDiffOn IM (IM).tangent ∞ (fun q => (⟨q,X.atPoint q⟩ : TangentBundle IM M)) e.baseSet
        from X.smooth.contMDiffOn)
    apply h₀.congr
    intro q hq
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq (X.atPoint q)
  let Q : M → ℝ := fun q => hw21ModelBilin (f q) (f q)
  have hQ : ContMDiffOn IM IR ∞ Q U := by
    have hm : ContMDiffOn IM 𝓘(ℝ,Gram E) ∞ (fun _ : M => hw21BilinGram (E := E) hw21ModelBilin) U :=
      contMDiffOn_const
    exact (hm.clm_apply hf).clm_apply hf
  have hEq : (fun q => hw21BumpMetricTerm p b q (X.atPoint q) (X.atPoint q)) =
      (fun q => b q * Q q) := rfl
  rw [hEq]
  apply contMDiff_of_tsupport
  intro q hq
  have hqb : q ∈ tsupport (b : M → ℝ) := by
    apply closure_mono ?_ hq
    intro z hz
    show b z ≠ 0
    intro h0
    exact hz (show b z * Q z = 0 by rw [h0,zero_mul])
  have hqC := (hQ q (hb hqb)).contMDiffAt ((chartAt E p).open_source.mem_nhds (hb hqb))
  have hm : ContMDiffAt IM 𝓘(ℝ,ℝ →L[ℝ] ℝ) ∞ (fun z : M => ContinuousLinearMap.mul ℝ ℝ (b z)) q :=
    (ContinuousLinearMap.mul ℝ ℝ).contMDiffAt.comp q b.contMDiff.contMDiffAt
  exact hm.clm_apply hqC

/-- Actual seed metric existence under the compactness in the printed
exercise, by a finite sum of these actual native chart contributions. -/
theorem hw21CompactSeedMetric_exists [CompactSpace M] : Nonempty (SmoothRiemannianMetric E M) := by
  classical
  have ex (p : M) : ∃ b : SmoothBumpFunction IM p,
      tsupport (b : M → ℝ) ⊆ (chartAt E p).source := by
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IM) p).mem_iff.mp
      ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
    exact ⟨b,hb⟩
  choose b hb using ex
  let U (p : M) := {q : M | 0 < b p q}
  have hU (p : M) : IsOpen (U p) := isOpen_lt continuous_const (b p).contMDiff.continuous
  have hc : (univ : Set M) ⊆ ⋃ p, U p := by
    intro q _
    refine mem_iUnion.2 ⟨q,?_⟩
    change 0 < b q q
    rw [(b q).eq_one]
    exact zero_lt_one
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU hc
  let G (q : M) : LinearMap.BilinForm ℝ E := ∑ p ∈ t, hw21BumpMetricTerm p (b p) q
  have hEval (q : M) (u v : E) :
      G q u v = ∑ p ∈ t, b p q * hw21ModelBilin (hw21TrivMap p q u) (hw21TrivMap p q v) := by
    simp only [G,LinearMap.sum_apply,hw21BumpMetricTerm_eval]
  have hSym (q : M) (u v : E) : G q u v = G q v u := by
    rw [hEval,hEval]
    exact Finset.sum_congr rfl (fun p _ => by rw [hw21ModelBilin_symmetric (hw21TrivMap p q u)])
  have hPos (q : M) (u : E) (hu : u ≠ 0) : 0 < G q u u := by
    obtain ⟨p,hp₀⟩ := mem_iUnion.1 (ht (mem_univ q))
    obtain ⟨hp,hqp⟩ := mem_iUnion.1 hp₀
    rw [hEval]
    apply Finset.sum_pos' (fun j _ => mul_nonneg (b j).nonneg (hw21ModelBilin_nonneg _))
    exact ⟨p,hp,by
      rw [← hw21BumpMetricTerm_eval]
      exact hw21BumpMetricTerm_positive p (b p) (hb p) hqp hu⟩
  refine ⟨⟨fun q => (show PositiveInnerProduct E from ⟨G q,hSym q,hPos q⟩),?_⟩⟩
  intro X
  have hs : ContMDiff IM IR ∞ (fun q : M =>
      ∑ p ∈ t, hw21BumpMetricTerm p (b p) q (X.atPoint q) (X.atPoint q)) :=
    contMDiff_finsetSum (t := t) (fun p _ => hw21BumpMetricTerm_smooth p (b p) (hb p) X)
  convert hs using 1
  funext q
  exact (hEval q _ _).trans (Finset.sum_congr rfl fun p _ => (hw21BumpMetricTerm_eval p (b p) q _ _).symm)

#print axioms hw21ModelBilin_positive
#print axioms hw21BumpMetricTerm_smooth
#print axioms hw21CompactSeedMetric_exists
end CannasHarness.Smooth.Ch27HW21NativePolar

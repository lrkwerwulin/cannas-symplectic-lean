import CannasHarness.Chapter13ActualHomework9Pairing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The genuine sum-of-squares bilinear form in any finite real basis. -/
def bookBasisSquareMetric (b : Basis ι ℝ V) : LinearMap.BilinForm ℝ V :=
  ∑ i, (b.coord i).smulRight (b.coord i)

omit [DecidableEq ι] in
theorem bookBasisSquareMetric_apply (b : Basis ι ℝ V) (x y : V) :
    bookBasisSquareMetric b x y=∑ i, b.coord i x * b.coord i y := by
  simp only [bookBasisSquareMetric,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]

noncomputable def bookBasisPositiveMetric (b : Basis ι ℝ V) : BookPositiveMetrics V := by
  refine ⟨bookBasisSquareMetric b, ?_, ?_⟩
  · intro x y
    simp only [bookBasisSquareMetric_apply,mul_comm]
  · intro x hx
    have hn : ∃ i, b.coord i x≠0 := by
      by_contra! h
      exact hx (b.forall_coord_eq_zero_iff.mp h)
    obtain ⟨i,hi⟩ := hn
    rw [bookBasisSquareMetric_apply]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (b.coord j x))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

theorem bookPositiveMetricConvex :
    Convex ℝ {G : LinearMap.BilinForm ℝ V | (∀ x y, G x y=G y x) ∧
      ∀ x, x≠0 → 0<G x x} := by
  intro G hG H hH a b ha hb hab
  have hgs := hG.1
  have hhs := hH.1
  constructor
  · intro x y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hgs x y,hhs x y]
  · intro x hx
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    have hg := hG.2 x hx
    have hh := hH.2 x hx
    rcases eq_or_lt_of_le ha with hzero|hpos
    · have hb1 : b=1 := by simpa only [←hzero,zero_add] using hab
      rw [←hzero,hb1,zero_mul,one_mul,zero_add]
      exact hh
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hg) (mul_nonneg hb hh.le)

abbrev BookMetricInterval := Set.Icc (0 : ℝ) 1
def bookMetricZeroTime : BookMetricInterval := ⟨0,le_rfl,zero_le_one⟩
def bookMetricOneTime : BookMetricInterval := ⟨1,zero_le_one,le_rfl⟩

abbrev bookMetricMatrixTopology (b : Basis ι ℝ V) : TopologicalSpace (BookPositiveMetrics V) :=
  TopologicalSpace.induced (fun G : BookPositiveMetrics V =>
    LinearMap.toMatrix b b.dualBasis G.1) inferInstance

def bookPositiveInterpolation (G₀ : BookPositiveMetrics V)
    (p : BookMetricInterval × BookPositiveMetrics V) : BookPositiveMetrics V :=
  ⟨(1-p.1.1) • p.2.1+p.1.1 • G₀.1,
    bookPositiveMetricConvex p.2.2 G₀.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1
      (sub_add_cancel 1 p.1.1)⟩

/-- Literal joint continuity and a strong contraction of the full positive
inner-product cone in its finite-dimensional matrix topology. -/
theorem bookPositiveMetrics_strongContraction (b : Basis ι ℝ V) :
    letI : TopologicalSpace (BookPositiveMetrics V) := bookMetricMatrixTopology b
    ∃ G₀ : BookPositiveMetrics V, ∃ H : BookMetricInterval × BookPositiveMetrics V →
        BookPositiveMetrics V,
      Continuous H ∧ (∀ G, H (bookMetricZeroTime,G)=G) ∧
      (∀ G, H (bookMetricOneTime,G)=G₀) ∧ ∀ t, H (t,G₀)=G₀ := by
  letI : TopologicalSpace (BookPositiveMetrics V) := bookMetricMatrixTopology b
  let G₀ := bookBasisPositiveMetric b
  refine ⟨G₀,bookPositiveInterpolation G₀,?_,?_,?_,?_⟩
  · let T := LinearMap.toMatrix b b.dualBasis
    let coord : BookPositiveMetrics V → Matrix ι ι ℝ := fun G => T G.1
    have hG : Continuous coord := continuous_induced_dom
    have ht : Continuous (fun p : BookMetricInterval × BookPositiveMetrics V => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun p : BookMetricInterval × BookPositiveMetrics V =>
        (1-p.1.1) • coord p.2) :=
      (continuous_const.sub ht).smul (hG.comp continuous_snd)
    have h2 : Continuous (fun p : BookMetricInterval × BookPositiveMetrics V =>
        p.1.1 • coord G₀) := ht.smul continuous_const
    apply continuous_induced_rng.mpr
    refine (h1.add h2).congr ?_
    intro p
    change (1-p.1.1) • T p.2.1+p.1.1 • T G₀.1 =
      T ((1-p.1.1) • p.2.1+p.1.1 • G₀.1)
    rw [map_add,map_smul,map_smul]
  · intro G
    apply Subtype.ext
    change (1-(0:ℝ)) • G.1+(0:ℝ) • G₀.1=G.1
    rw [sub_zero,one_smul,zero_smul,add_zero]
  · intro G
    apply Subtype.ext
    change (1-(1:ℝ)) • G.1+(1:ℝ) • G₀.1=G₀.1
    rw [sub_self,zero_smul,one_smul,zero_add]
  · intro t
    apply Subtype.ext
    change (1-t.1) • G₀.1+t.1 • G₀.1=G₀.1
    rw [←add_smul,sub_add_cancel,one_smul]

#print axioms bookBasisPositiveMetric
#print axioms bookPositiveMetricConvex
#print axioms bookPositiveMetrics_strongContraction
end CannasHarness.Smooth.HW09ActualPsi

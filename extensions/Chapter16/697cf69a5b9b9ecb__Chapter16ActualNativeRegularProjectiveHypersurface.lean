import CannasHarness.Chapter16ActualComplexRegularHypersurfaceIFT
import CannasHarness.Chapter16ActualHomogeneousProjectiveZero
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! At every point of the actual homogeneous projective zero set where
some actual affine complex partial is nonzero, a genuine native
holomorphic ambient chart cuts out the given zero set by its last coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
local notation "V" => OrdinaryProjectiveModel
local notation "Q" => ActualOrdinaryProjective
local notation "W" => fun n : ℕ => V n × ℂ

/-- Keep all affine coordinates other than j in their exact order, and
move the actual j-th affine coordinate into the final factor. -/
def actualAffineNormalSplit {n : ℕ} (j : Fin (n+1)) : V (n+1) ≃L[ℂ] W n where
  toFun z := (Fin.removeNth j z,z j)
  invFun p := Fin.insertNth j p.2 p.1
  left_inv z := Fin.insertNth_self_removeNth j z
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact @Fin.removeNth_insertNth n (fun _ => ℂ) j p.2 p.1
    · change @Fin.insertNth n (fun _ => ℂ) j p.2 p.1 j = p.2
      exact @Fin.insertNth_apply_same n (fun _ => ℂ) j p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi (fun k => continuous_apply (j.succAbove k))).prodMk
    (continuous_apply j)
  continuous_invFun := by
    apply continuous_pi
    intro k
    rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨m,rfl⟩
    · subst k
      simpa only [Fin.insertNth_apply_same] using
        (show Continuous (fun p : W n => p.2) from continuous_snd)
    · have he :
        (fun p : W n => @Fin.insertNth n (fun _ => ℂ) j p.2 p.1 (j.succAbove m)) =
          ((fun z : V n => z m) ∘ fun p : W n => p.1) :=
        funext (fun p => @Fin.insertNth_apply_succAbove n (fun _ => ℂ) j p.2 p.1 m)
      rw [he]
      exact (show Continuous fun z : V n => z m from continuous_apply m).comp continuous_fst

theorem actualAffineNormalSplit_symm_normal {n : ℕ} (j : Fin (n+1)) :
    (actualAffineNormalSplit j).symm (0,1) = Pi.single j (1 : ℂ) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨m,rfl⟩
  · subst k
    change @Fin.insertNth n (fun _ => ℂ) j 1 (0 : V n) j = _
    rw [Fin.insertNth_apply_same,Pi.single_eq_same]
  · change @Fin.insertNth n (fun _ => ℂ) j 1 (0 : V n) (j.succAbove m) = _
    rw [Fin.insertNth_apply_succAbove,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
    rfl

theorem actualAffineNormalSplit_partial {n : ℕ} (j : Fin (n+1)) {f : V (n+1) → ℂ}
    {z : V (n+1)} (hf : DifferentiableAt ℂ f z) :
    fderiv ℂ (f ∘ (actualAffineNormalSplit j).symm) (actualAffineNormalSplit j z) (0,1) =
      fderiv ℂ f z (Pi.single j (1 : ℂ)) := by
  let S := actualAffineNormalSplit j
  have hF : HasFDerivAt f (fderiv ℂ f z) (S.symm (S z)) := by
    rw [S.symm_apply_apply]
    exact hf.hasFDerivAt
  have hS : HasFDerivAt (S.symm : W n → V (n+1))
      (S.symm : W n →L[ℂ] V (n+1)) (S z) :=
    (S.symm : W n →L[ℂ] V (n+1)).hasFDerivAt
  have h := DFunLike.congr_fun (hF.comp (S z) hS).fderiv (0,1)
  exact h.trans (congrArg (fderiv ℂ f z) (actualAffineNormalSplit_symm_normal j))

@[reducible] local instance instRegularProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n
local instance instRegularProjectiveManifold (n : ℕ) :
    IsManifold 𝓘(ℂ,V n) ω (Q n) := actualOrdinaryProjective_isManifold n

variable {n k : ℕ}
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "J" => 𝓘(ℂ,W n)

structure NativeRegularProjectiveZeroWindow (P : ActualHomogeneousPolynomial (n+2) k)
    (p : Q (n+1)) where
  chart : OpenPartialHomeomorph (Q (n+1)) (W n)
  center_source : p ∈ chart.source
  forward_analytic : ContMDiffOn I J ω chart chart.source
  inverse_window : Set (W n)
  inverse_open : IsOpen inverse_window
  center_target : chart p ∈ inverse_window
  inverse_sub : inverse_window ⊆ chart.target
  inverse_analytic : ContMDiffOn J I ω chart.symm inverse_window
  zero_iff : ∀ q ∈ chart.source, q ∈ actualHomogeneousProjectiveZero P ↔ (chart q).2 = 0

/-- This is in the already fixed ordinary projective atlas, not just in
an abstract Euclidean replacement of the projective zero locus. -/
def actualNativeRegularProjectiveZeroWindow
    (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
    (i : Fin (n+2)) (j : Fin (n+1))
    (hp : p ∈ (ordinaryStdChart i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (ordinaryStdChart i p)
      (Pi.single j (1 : ℂ)) ≠ 0) :
    NativeRegularProjectiveZeroWindow P p := by
  let c := ordinaryStdChart i
  let z := c p
  let S := actualAffineNormalSplit j
  let Φ := actualHomogeneousDehomogenize P i
  let F : W n → ℂ := Φ ∘ S.symm
  have hΦ : ContDiff ℂ ω Φ := actualHomogeneousDehomogenize_analytic P i
  have hF : ContDiff ℂ ω F := hΦ.comp S.symm.contDiff
  have hpart : fderiv ℂ F (S z) (0,1) ≠ 0 :=
    fun hz => h ((actualAffineNormalSplit_partial j (hΦ.differentiable (by simp) z)).symm.trans hz)
  let A := actualComplexRegularZeroWindow hF hpart
  let b := c.transHomeomorph S.toHomeomorph
  let e := b.trans A.chart
  have hbt : b.target = univ := by
    change (S.symm : W n → V (n+1)) ⁻¹' c.target = univ
    rw [ordinaryStdChart_target,preimage_univ]
  have hs : e.source ⊆ c.source := by
    change (b.trans A.chart).source ⊆ c.source
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  have he : ∀ q : Q (n+1), e q = complexSectionChartMap F (S (c q)) := by
    intro q
    change A.chart (S (c q)) = _
    rw [A.forward]
  have hi : ∀ q : W n, e.symm q = c.symm (S.symm (A.chart.symm q)) := fun _ => rfl
  have hout : p ∈ e.source := by
    change p ∈ (b.trans A.chart).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp,A.center_source⟩
  have hin : A.inverse_window ⊆ e.target := by
    change A.inverse_window ⊆ (b.trans A.chart).target
    rw [OpenPartialHomeomorph.trans_target,hbt,preimage_univ,inter_univ]
    exact A.inverse_window_sub
  have hc : c ∈ maximalAtlas I ω (Q (n+1)) := by
    apply subset_maximalAtlas
    exact mem_range_self i
  have hc₁ : ContMDiffOn I I ω c c.source := contMDiffOn_of_mem_maximalAtlas hc
  have hc₂ : ContMDiff I I ω c.symm := by
    apply contMDiffOn_univ.mp
    have hc₂ := contMDiffOn_symm_of_mem_maximalAtlas hc
    rwa [ordinaryStdChart_target] at hc₂
  have hfor' : ContDiff ℂ ω (fun x : V (n+1) => complexSectionChartMap F (S x)) :=
    (contDiff_fst.prodMk hF).comp S.contDiff
  have hfor : ContMDiffOn I J ω e e.source := by
    have hh : ContMDiffOn I J ω ((fun x : V (n+1) => complexSectionChartMap F (S x)) ∘ c)
        e.source := hfor'.contMDiff.contMDiffOn.comp (hc₁.mono hs) subset_preimage_univ
    exact hh.congr (fun q _ => he q)
  have hi' : ContMDiffOn J I ω e.symm A.inverse_window := by
    have hh : ContMDiffOn J I ω ((c.symm ∘ S.symm) ∘ A.chart.symm) A.inverse_window :=
      ((hc₂.comp S.symm.contDiff.contMDiff).contMDiffOn).comp
        A.inverse_analytic.contMDiffOn subset_preimage_univ
    exact hh.congr (fun q _ => hi q)
  refine ⟨e,hout,hfor,A.inverse_window,A.inverse_open,A.center_target,hin,hi',?_⟩
  intro q hq
  rw [actualHomogeneousDehomogenize_chart_zero_iff P i q (hs hq),he]
  change Φ (c q) = 0 ↔ Φ (S.symm (S (c q))) = 0
  rw [S.symm_apply_apply]

namespace NativeRegularProjectiveZeroWindow

variable {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
    (A : NativeRegularProjectiveZeroWindow P p)

def slice : Set (V n) := (fun x : V n => (x,(0 : ℂ))) ⁻¹' A.inverse_window

theorem slice_open : IsOpen A.slice :=
  A.inverse_open.preimage (continuous_id.prodMk continuous_const)

def localParam : V n → Q (n+1) := fun x => A.chart.symm (x,0)

theorem localParam_analytic : ContMDiffOn 𝓘(ℂ,V n) I ω A.localParam A.slice :=
  A.inverse_analytic.comp (contDiff_prodMk_left (0 : ℂ)).contMDiff.contMDiffOn
    (fun _ hx => hx)

theorem localParam_exact {x : V n} (hx : x ∈ A.slice) :
    A.localParam x ∈ A.chart.source ∧ A.chart (A.localParam x) = (x,0) ∧
      A.localParam x ∈ actualHomogeneousProjectiveZero P := by
  have ht : (x,0) ∈ A.chart.target := A.inverse_sub hx
  have hs : A.localParam x ∈ A.chart.source := A.chart.map_target ht
  have hv : A.chart (A.localParam x) = (x,0) := A.chart.right_inv ht
  exact ⟨hs,hv,(A.zero_iff _ hs).mpr (congrArg Prod.snd hv)⟩

theorem actual_local_zero_param_iff {q : Q (n+1)}
    (hs : q ∈ A.chart.source) (ht : A.chart q ∈ A.inverse_window) :
    q ∈ actualHomogeneousProjectiveZero P ↔ ∃ x ∈ A.slice, A.localParam x = q := by
  constructor
  · intro hz
    have hz := (A.zero_iff q hs).mp hz
    have hp : A.chart q = ((A.chart q).1,(0 : ℂ)) := Prod.ext rfl hz
    refine ⟨(A.chart q).1,?_,?_⟩
    · change ((A.chart q).1,0) ∈ A.inverse_window
      rwa [← hp]
    · change A.chart.symm ((A.chart q).1,0) = q
      rw [← hp]
      exact A.chart.left_inv hs
  · rintro ⟨x,hx,rfl⟩
    exact (A.localParam_exact hx).2.2

end NativeRegularProjectiveZeroWindow

#print axioms actualAffineNormalSplit
#print axioms actualAffineNormalSplit_symm_normal
#print axioms actualAffineNormalSplit_partial
#print axioms actualNativeRegularProjectiveZeroWindow
#print axioms NativeRegularProjectiveZeroWindow.localParam_analytic
#print axioms NativeRegularProjectiveZeroWindow.localParam_exact
#print axioms NativeRegularProjectiveZeroWindow.actual_local_zero_param_iff
end CannasHarness.Ch16RegularProjectiveHypersurface

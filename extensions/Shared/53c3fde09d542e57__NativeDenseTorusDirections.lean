import CannasHarness.ClosedSubgroupIntegralAnnihilator
import CannasHarness.BaireHyperplanes

set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.Smooth.Ch27NativeDenseTorusDirections
open Ch27IntegerTorus Ch27TorusNativeOneParameter
open CannasHarness.ClosedSubgroupIntegralAnnihilator

private def oneParameterGroup {n : ℕ} (x : TorusVector n) : Multiplicative ℝ →* PeriodOneGroup n where
  toFun t := periodOneTorusOneParameter x t.toAdd
  map_one' := periodOneTorusOneParameter_zero x
  map_mul' s t := periodOneTorusOneParameter_add x s.toAdd t.toAdd

theorem torusOneParameter_dense_of_no_integral_annihilator {n : ℕ} (x : TorusVector n)
    (hx : ∀ z : Fin n → ℤ, z ≠ 0 → (∑ i, (z i : ℝ) * x i) ≠ 0) :
    DenseRange (periodOneTorusOneParameter x) := by
  let f := oneParameterGroup x
  let J := f.range.topologicalClosure
  have hJ : (J : Set (PeriodOneGroup n)) = closure (range (periodOneTorusOneParameter x)) :=
    Subgroup.topologicalClosure_coe
  let q := (quotientCoordinatesAddHom n).toMultiplicative
  let G : AddSubgroup (TorusVector n) := (J.comap q).toAddSubgroup
  have hq : Continuous (fun y : TorusVector n ↦ q (Multiplicative.ofAdd y)) :=
    (quotientCoordinates_isOpenQuotientMap n).continuous
  have hG : IsClosed (G : Set (TorusVector n)) := f.range.isClosed_topologicalClosure.preimage hq
  have hInt (z : Fin n → ℤ) : (fun i ↦ (z i : ℝ)) ∈ G := by
    have h : quotientCoordinates (fun i ↦ (z i : ℝ)) = 0 :=
      (quotientCoordinates_eq_zero_iff _).2 ⟨z,rfl⟩
    change Multiplicative.ofAdd (quotientCoordinates (fun i ↦ (z i : ℝ))) ∈ J
    rw [h]
    exact J.one_mem
  have hline : x ∈ ClosedAddGroupQuotient.linePart G := by
    intro t
    change f (Multiplicative.ofAdd t) ∈ J
    exact f.range.le_topologicalClosure ⟨Multiplicative.ofAdd t,rfl⟩
  have hGT : G = ⊤ := by
    by_contra h
    obtain ⟨z,hz,he⟩ := exists_integral_annihilator n G hG h hInt
    exact hx z hz (he x hline)
  have hJT : J = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨y,hy⟩ := (quotientCoordinates_isOpenQuotientMap n).surjective g.toAdd
    have hm : y ∈ G := by rw [hGT]; exact AddSubgroup.mem_top y
    change q (Multiplicative.ofAdd y) ∈ J at hm
    change Multiplicative.ofAdd (quotientCoordinates y) ∈ J at hm
    simpa only [hy, ofAdd_toAdd] using hm
  apply dense_iff_closure_eq.mpr
  rw [← hJ, hJT, Subgroup.coe_top]

/-- Directions whose actual period-one torus trajectory is dense form a
dense subset of the real Lie algebra. -/
theorem dense_torusOneParameter_directions (n : ℕ) :
    Dense {x : TorusVector n | DenseRange (periodOneTorusOneParameter x)} := by
  classical
  let Z := {z : Fin n → ℤ // z ≠ 0}
  let L (z : Z) : TorusVector n →L[ℝ] ℝ := ∑ i, (z.val i : ℝ) • ContinuousLinearMap.proj i
  have hL (z : Z) (x : TorusVector n) : L z x = ∑ i, (z.val i : ℝ) * x i := by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hn (z : Z) : L z ≠ 0 := by
    intro h
    apply z.property
    funext i
    have he : L z (Pi.single i 1) = 0 :=
      congrArg (fun l : TorusVector n →L[ℝ] ℝ ↦ l (Pi.single i 1)) h
    rw [hL] at he
    have he' : (∑ j, (z.val j : ℝ) * (Pi.single i (1 : ℝ) : TorusVector n) j) = (z.val i : ℝ) := by
      simp [Pi.single_apply, mul_ite]
    rw [he'] at he
    exact Int.cast_eq_zero.mp he
  let Bad : Set (TorusVector n) := {x | ∃ z : Z, L z x = 0}
  have hCov : Bad ⊆ ⋃ z : Z, (L z) ⁻¹' {0} := by
    rintro x ⟨z,hz⟩
    exact mem_iUnion.mpr ⟨z,hz⟩
  have h := BaireHyperplanes.dense_compl_hyperplane_cover Bad L (fun _ ↦ 0) hn hCov
  refine h.mono fun x hx ↦ torusOneParameter_dense_of_no_integral_annihilator x (fun z hz he ↦ ?_)
  exact hx ⟨⟨z,hz⟩,(hL _ _).trans he⟩

end CannasHarness.Smooth.Ch27NativeDenseTorusDirections

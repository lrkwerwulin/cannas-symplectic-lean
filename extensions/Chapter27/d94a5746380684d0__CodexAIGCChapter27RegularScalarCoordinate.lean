import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section

open Set
open scoped ContDiff

namespace CannasHarness.Chapter27RegularScalarCoordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
/-- Straighten a regular scalar function in the same Banach model. The
coordinate map has derivative the identity at the center. -/
theorem regularScalar_local_linear_coordinate
    (h : E → ℝ) (U : Set E) (ho : IsOpen U) (x : E) (hx : x ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) (L : E →L[ℝ] ℝ) (hd : HasFDerivAt h L x) (hL : L ≠ 0) :
    ∃ (e : OpenPartialHomeomorph E E) (v : E),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = 0 ∧ L v = 1 ∧
      (∀ y ∈ e.source, L (e y) = h y - h x) := by
  have hex : ∃ u : E, L u ≠ 0 := by
    by_contra! hzero
    apply hL
    ext u
    exact hzero u
  obtain ⟨u, hu⟩ := hex
  let v := (L u)⁻¹ • u
  have hv : L v = 1 := by
    simp [v, map_smul, smul_eq_mul, hu]
  let T : E → E := fun y ↦ y - x
  let k : E → ℝ := fun y ↦ h y - h x - L (T y)
  let ψ : E → E := fun y ↦ T y + k y • v
  have hT : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hk : ContDiffOn ℝ ∞ k U := (hh.sub contDiff_const.contDiffOn).sub
    (L.contDiff.comp hT).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ U := hT.contDiffOn.add (hk.smul contDiff_const.contDiffOn)
  have dT : HasFDerivAt T (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const x
  have dLT : HasFDerivAt (fun y ↦ L (T y)) L x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using L.hasFDerivAt.comp x dT
  have dk : HasFDerivAt k (0 : E →L[ℝ] ℝ) x := by
    have dk' := (hd.sub_const (h x)).sub dLT
    rw [sub_self] at dk'
    change HasFDerivAt ((fun y => h y - h x) - (fun y => L (T y))) (0 : E →L[ℝ] ℝ) x
    exact dk' 
  have dψ : HasFDerivAt ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have dp := dT.add (dk.smul_const v)
    rw [ContinuousLinearMap.zero_smulRight, add_zero] at dp
    change HasFDerivAt (T + fun y => k y • v) (ContinuousLinearMap.id ℝ E) x
    exact dp
  have H := hψ.contDiffAt (ho.mem_nhds hx)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e₀ := H.toOpenPartialHomeomorph ψ dψ hn
  let e := e₀.restrOpen U ho
  have he : (e : E → E) = ψ := H.toOpenPartialHomeomorph_coe dψ hn
  refine ⟨e,v,⟨H.mem_toOpenPartialHomeomorph_source dψ hn,hx⟩,inter_subset_right,?_,hv,?_⟩
  · rw [he]
    simp [ψ,T,k]
  · intro y _
    rw [he]
    change L (T y + k y • v) = _
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one]
    dsimp only [k]
    ring

end CannasHarness.Chapter27RegularScalarCoordinate

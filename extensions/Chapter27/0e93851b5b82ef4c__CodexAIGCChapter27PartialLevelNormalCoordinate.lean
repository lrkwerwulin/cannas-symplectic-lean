import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Vector-valued version of the regular same-space inverse coordinate
step, with the correction confined to the critical parameter directions.
The quadratic normal variable is unchanged, as required by the
Morse–Bott restriction argument in Atiyah §2 / Cannas Homework 21. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter27PartialLevelNormalCoordinate

variable {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option backward.isDefEq.respectTransparency false in
/-- A right inverse landing entirely in the critical tangent parameter
produces an actual open chart with the vector constraint linearized and
the normal coordinate untouched up to its fixed center translation. -/
theorem regularVector_linear_coordinate_preserving_normal
    (f : K × N → W) (U : Set (K × N)) (ho : IsOpen U) (x : K × N) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : K × N →L[ℝ] W) (hd : HasFDerivAt f L x)
    (B : W →L[ℝ] K) (hB : ∀ z : W, L (B z, 0) = z) :
    ∃ e : OpenPartialHomeomorph (K × N) (K × N),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = 0 ∧
      ∀ y ∈ e.source, L (e y) = f y - f x ∧ (e y).2 = y.2-x.2 := by
  let T : K × N → K × N := fun y ↦ y-x
  let k : K × N → W := fun y ↦ f y-f x-L (T y)
  let S : W →L[ℝ] K × N := B.prod 0
  let ψ : K × N → K × N := fun y ↦ T y + S (k y)
  have hT : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hk : ContDiffOn ℝ ∞ k U := (hf.sub contDiff_const.contDiffOn).sub
    (L.contDiff.comp hT).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ U := hT.contDiffOn.add (S.contDiff.comp_contDiffOn hk)
  have dT : HasFDerivAt T (ContinuousLinearMap.id ℝ (K × N)) x := (hasFDerivAt_id x).sub_const x
  have dLT : HasFDerivAt (fun y ↦ L (T y)) L x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using L.hasFDerivAt.comp x dT
  have dk : HasFDerivAt k (0 : K × N →L[ℝ] W) x := by
    have dk' := (hd.sub_const (f x)).sub dLT
    rw [sub_self] at dk'
    change HasFDerivAt ((fun y => f y - f x) - (fun y => L (T y))) (0 : K × N →L[ℝ] W) x
    exact dk'
  have dSK : HasFDerivAt (fun y ↦ S (k y)) (0 : K × N →L[ℝ] K × N) x := by
    simpa only [ContinuousLinearMap.comp_zero, Function.comp_def] using S.hasFDerivAt.comp x dk
  have dψ : HasFDerivAt ψ (ContinuousLinearEquiv.refl ℝ (K × N) : K × N →L[ℝ] K × N) x := by
    have dp := dT.add dSK
    rw [add_zero] at dp
    change HasFDerivAt (T + fun y => S (k y)) (ContinuousLinearMap.id ℝ (K × N)) x
    exact dp
  have H := hψ.contDiffAt (ho.mem_nhds hx)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e₀ := H.toOpenPartialHomeomorph ψ dψ hn
  let e := e₀.restrOpen U ho
  have he : (e : K × N → K × N) = ψ := H.toOpenPartialHomeomorph_coe dψ hn
  refine ⟨e,⟨H.mem_toOpenPartialHomeomorph_source dψ hn,hx⟩,inter_subset_right,?_,?_⟩
  · rw [he]
    simp [ψ,T,k]
  · intro y _
    rw [he]
    constructor
    · change L (T y + S (k y)) = f y-f x
      have hright : L (S (k y)) = k y := hB (k y)
      rw [map_add,hright]
      dsimp only [k]
      abel
    · simp [ψ,T,S]

/-- In that same chart the actual level equation becomes the kernel
constraint and the supplied centered normal height is literally preserved. -/
theorem regularVector_level_and_normal_height
    (f : K × N → W) (U : Set (K × N)) (ho : IsOpen U) (hx : 0 ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : K × N →L[ℝ] W) (hd : HasFDerivAt f L 0)
    (B : W →L[ℝ] K) (hB : ∀ z : W, L (B z, 0) = z) (Q : N → ℝ) :
    ∃ e : OpenPartialHomeomorph (K × N) (K × N),
      0 ∈ e.source ∧ e.source ⊆ U ∧ e 0 = 0 ∧
      ∀ y ∈ e.source, (f y = f 0 ↔ e y ∈ L.ker) ∧ Q (e y).2 = Q y.2 := by
  obtain ⟨e,he,hsub,he0,h⟩ := regularVector_linear_coordinate_preserving_normal f U ho 0 hx hf L hd B hB
  refine ⟨e,he,hsub,he0,?_⟩
  intro y hy
  obtain ⟨hl,hn⟩ := h y hy
  constructor
  · change f y = f 0 ↔ L (e y) = 0
    rw [hl,sub_eq_zero]
  · rw [hn]
    simp

end CannasHarness.Chapter27PartialLevelNormalCoordinate

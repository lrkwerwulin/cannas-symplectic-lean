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

namespace CannasHarness.Chapter27PartialLevelCmCoordinate

variable {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option backward.isDefEq.respectTransparency false in
/-- A right inverse landing entirely in the critical tangent parameter
produces an actual open chart with the vector constraint linearized and
the normal coordinate untouched up to its fixed center translation. -/
theorem regularVector_cm_coordinate_preserving_normal
    (m : WithTop ℕ∞) (hm : m ≠ 0) (hmf : m ≠ ∞)
    (f : K × N → W) (U : Set (K × N)) (ho : IsOpen U) (x : K × N) (hx : x ∈ U)
    (hf : ContDiffOn ℝ m f U) (L : K × N →L[ℝ] W) (hd : HasFDerivAt f L x)
    (B : W →L[ℝ] K) (hB : ∀ z : W, L (B z, 0) = z) :
    ∃ e : OpenPartialHomeomorph (K × N) (K × N),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = 0 ∧
      ContDiffOn ℝ m e e.source ∧ ContDiffOn ℝ m e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ (K × N)) x ∧
      ∀ y ∈ e.source, L (e y) = f y - f x ∧ (e y).2 = y.2-x.2 := by
  let T : K × N → K × N := fun y ↦ y-x
  let k : K × N → W := fun y ↦ f y-f x-L (T y)
  let S : W →L[ℝ] K × N := B.prod 0
  let ψ : K × N → K × N := fun y ↦ T y + S (k y)
  have hT : ContDiff ℝ m T := contDiff_id.sub contDiff_const
  have hk : ContDiffOn ℝ m k U := (hf.sub contDiff_const.contDiffOn).sub
    (L.contDiff.comp hT).contDiffOn
  have hψ : ContDiffOn ℝ m ψ U := hT.contDiffOn.add (S.contDiff.comp_contDiffOn hk)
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
  let e₀ := H.toOpenPartialHomeomorph ψ dψ hm
  have hx₀ : x ∈ e₀.source := H.mem_toOpenPartialHomeomorph_source dψ hm
  have ht₀ : ContDiffAt ℝ m e₀.symm (ψ x) := H.to_localInverse dψ hm
  obtain ⟨V,hVo,hVx,hV⟩ := ht₀.contDiffOn' le_rfl (fun h ↦ (hmf h).elim)
  let e₁ := (e₀.symm.restrOpen V hVo).symm
  let e := e₁.restrOpen U ho
  have he : (e : K × N → K × N) = ψ := H.toOpenPartialHomeomorph_coe dψ hm
  have hi : (e.symm : K × N → K × N) = e₀.symm := rfl
  have hsrc : e.source ⊆ U := inter_subset_right
  have htar : e.target ⊆ V := fun _ hy ↦ hy.1.2
  have hex : x ∈ e.source := by
    refine ⟨⟨hx₀,?_⟩,hx⟩
    exact hVx
  have hzero : e x = 0 := by
    rw [he]
    simp [ψ,T,k]
  refine ⟨e,hex,hsrc,hzero,?_,?_,?_,?_⟩
  · rw [he]
    exact hψ.mono hsrc
  · rw [hi]
    exact hV.mono (fun y hy ↦ ⟨mem_insert_of_mem _ (mem_univ _), htar hy⟩)
  · rw [he]
    exact dψ
  · intro y _
    rw [he]
    constructor
    · change L (T y + S (k y)) = f y-f x
      have hright : L (S (k y)) = k y := hB (k y)
      rw [map_add,hright]
      dsimp only [k]
      abel
    · simp [ψ,T,S]

end CannasHarness.Chapter27PartialLevelCmCoordinate

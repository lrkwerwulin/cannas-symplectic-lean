import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch27JointRegularCoordinate

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [CompleteSpace E] in
/-- Surjectivity of the fixed-prefix derivative and nonvanishing of the
last derivative on its kernel give surjectivity of the joint derivative. -/
theorem joint_surjective (L : E →L[ℝ] W) (l : E →L[ℝ] ℝ)
    (hL : Surjective L) (h : ∃ w ∈ L.ker, l w ≠ 0) : Surjective (L.prod l) := by
  obtain ⟨w,hw,hwn⟩ := h
  intro b
  obtain ⟨u,hu⟩ := hL b.1
  refine ⟨u + ((b.2 - l u) / l w) • w, Prod.ext ?_ ?_⟩
  · change L (u + ((b.2 - l u) / l w) • w) = b.1
    rw [map_add, map_smul, hu, show L w = 0 from hw, smul_zero, add_zero]
  · change l (u + ((b.2 - l u) / l w) • w) = b.2
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwn]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously straighten all components of a smooth submersion
using the identity-derivative correction. -/
theorem joint_open_linear_coordinate [FiniteDimensional ℝ W]
    (F : E → W) (U : Set E) (ho : IsOpen U) (x : E) (hx : x ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (D : E →L[ℝ] W)
    (hd : HasFDerivAt F D x) (hD : Surjective D) :
    ∃ (e : OpenPartialHomeomorph E E) (R : W →L[ℝ] E),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = 0 ∧
      D.comp R = ContinuousLinearMap.id ℝ W ∧
      ∀ y ∈ e.source, D (e y) = F y - F x := by
  obtain ⟨R,hR⟩ := D.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hD)
  let T : E → E := fun y ↦ y-x
  let k : E → W := fun y ↦ F y-F x-D (T y)
  let ψ : E → E := fun y ↦ T y + R (k y)
  have hT : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hk : ContDiffOn ℝ ∞ k U := (hF.sub contDiff_const.contDiffOn).sub
    (D.contDiff.comp hT).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ U := hT.contDiffOn.add (R.contDiff.comp_contDiffOn hk)
  have dT : HasFDerivAt T (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const x
  have dDT : HasFDerivAt (fun y ↦ D (T y)) D x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using D.hasFDerivAt.comp x dT
  have dk : HasFDerivAt k (0 : E →L[ℝ] W) x := by
    have dk' := (hd.sub_const (F x)).sub dDT
    rw [sub_self] at dk'
    exact dk'
  have dRk : HasFDerivAt (fun y ↦ R (k y)) (0 : E →L[ℝ] E) x := by
    simpa only [ContinuousLinearMap.comp_zero, Function.comp_def] using R.hasFDerivAt.comp x dk
  have dψ : HasFDerivAt ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have dp := dT.add dRk
    rwa [add_zero] at dp
  have H := hψ.contDiffAt (ho.mem_nhds hx)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e₀ := H.toOpenPartialHomeomorph ψ dψ hn
  let e := e₀.restrOpen U ho
  have he : (e : E → E) = ψ := H.toOpenPartialHomeomorph_coe dψ hn
  refine ⟨e,R,⟨H.mem_toOpenPartialHomeomorph_source dψ hn,hx⟩,inter_subset_right,?_,hR,?_⟩
  · rw [he]
    simp [ψ,T,k]
  · intro y _
    rw [he]
    change D (T y + R (k y)) = F y - F x
    have hright : D (R (k y)) = k y :=
      congrArg (fun q : W →L[ℝ] W ↦ q (k y)) hR
    rw [map_add, hright]
    dsimp only [k]
    abel

end CannasHarness.Smooth.Ch27JointRegularCoordinate

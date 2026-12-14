import CannasHarness.Chapter24ActualWeightedCrossPivotStabilizer

/-! Cannas da Silva §24.5: a genuine invariant open representative
neighborhood of an actual centered stabilizer-ball overlap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedCrossPivotStabilizerGerm

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedCrossPivotStabilizer

variable {n : ℕ}

/-- Shrink in the true old affine chart, then intersect all finitely
many stabilizer preimages. The same actual forward branch is equivariant
on the resulting invariant open set and maps into the selected other ball.
No openness of its image or global orbifold atlas is asserted. -/
theorem actualWeightedCrossPivot_stabilizer_openGerm (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let F := actualWeightedCrossPivot w i j ((sliceVector i v).val j)
    let e := actualWeightedCrossPivotStabilizerEquiv w i j hj v hv
    ∃ U : Set (Transverse i), IsOpen U ∧ v ∈ U ∧
      U ⊆ Metric.ball v r ∧ U ⊆ {x | (sliceVector i x).val j ≠ 0} ∧
      MapsTo F U (Metric.ball (F v) s) ∧ ContDiffOn ℂ 1 F U ∧
      (∀ g : actualWeightedAffineStabilizer w i v, MapsTo (residualScale w i g.val) U U) ∧
      (∀ g : actualWeightedAffineStabilizer w i v, ∀ x ∈ U,
        F (residualScale w i g.val x) = residualScale w j (e g).val (F x)) ∧
      (∀ x ∈ U, (weightedCoordinateChart w j hj (residualMk w j (F x))).val =
        (weightedCoordinateChart w i hi (residualMk w i x)).val) := by
  let F := actualWeightedCrossPivot w i j ((sliceVector i v).val j)
  let H := actualWeightedAffineStabilizer w i v
  letI : Finite (Residual w i) := residual_finite w i hi
  letI : Finite H := Finite.of_injective (fun g : H => g.val) Subtype.val_injective
  have hF : ContDiffAt ℂ 1 F v :=
    (actualWeightedCrossPivot_contDiffAt w i j hj v hv).of_le (by simp)
  have hSource : ∀ᶠ x : Transverse i in 𝓝 v, x ∈ Metric.ball v r :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hOverlap : ∀ᶠ x : Transverse i in 𝓝 v, (sliceVector i x).val j ≠ 0 :=
    (actualWeightedCrossPivotOverlap_open i j hji).mem_nhds hv
  have hTarget : ∀ᶠ x : Transverse i in 𝓝 v, F x ∈ Metric.ball (F v) s :=
    hF.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs))
  have hAll : ∀ᶠ x : Transverse i in 𝓝 v,
      x ∈ Metric.ball v r ∧ (sliceVector i x).val j ≠ 0 ∧
      F x ∈ Metric.ball (F v) s ∧ ContDiffAt ℂ 1 F x :=
    hSource.and (hOverlap.and (hTarget.and (hF.eventually (by simp))))
  obtain ⟨U₀,hU₀,hUOpen,hUv⟩ := mem_nhds_iff.mp hAll
  let U : Set (Transverse i) := ⋂ g : H, residualScale w i g.val ⁻¹' U₀
  have hOpen : IsOpen U := isOpen_iInter_of_finite fun g =>
    hUOpen.preimage (actualWeightedResidual_isometry w i hi g.val).continuous
  have hCenter : v ∈ U := by
    apply mem_iInter.mpr
    intro g
    change residualScale w i g.val v ∈ U₀
    have hg := (actualWeightedAffineStabilizer_mem w i v g.val).1 g.property
    rw [hg]
    exact hUv
  have hSub : U ⊆ U₀ := by
    intro x hx
    have hOne : residualScale w i (1 : Residual w i) x ∈ U₀ :=
      mem_iInter.mp hx (1 : H)
    have hx1 : residualScale w i (1 : Residual w i) x = x := (residualAction w i).one_smul x
    rwa [hx1] at hOne
  have hInv : ∀ g : H, MapsTo (residualScale w i g.val) U U := by
    intro g x hx
    apply mem_iInter.mpr
    intro h
    change residualScale w i h.val (residualScale w i g.val x) ∈ U₀
    have hxg : residualScale w i (h.val*g.val) x ∈ U₀ := mem_iInter.mp hx (h*g)
    have he : residualScale w i (h.val*g.val) x =
        residualScale w i h.val (residualScale w i g.val x) := (residualAction w i).mul_smul h.val g.val x
    rwa [he] at hxg
  refine ⟨U,hOpen,hCenter,fun _ hx => (hU₀ (hSub hx)).1,fun _ hx => (hU₀ (hSub hx)).2.1,
    fun _ hx => (hU₀ (hSub hx)).2.2.1,fun _ hx => (hU₀ (hSub hx)).2.2.2.contDiffWithinAt,
    hInv,fun g x _ => actualWeightedCrossPivot_stabilizer_equivariant w i j hj v hv g x,?_⟩
  intro x hx
  exact actualWeightedCrossPivot_quotient_eq w i j hi hj hv x (hU₀ (hSub hx)).2.1

#print axioms actualWeightedCrossPivot_stabilizer_openGerm

end CannasHarness.Chapter24ActualWeightedCrossPivotStabilizerGerm

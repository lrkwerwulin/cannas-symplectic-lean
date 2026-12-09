import CannasHarness.Ch22NativeCoadjointAction
import CannasHarness.Ch22NativeAdjointBracket
import CannasHarness.Ch22AdjointMixedDeriv
import CannasHarness.Ch22CoadjointInfinitesimalCurve

/-! Cannas Homework 17(1), printed 139/PDF147:b003.
The genuine tangent adjoint is differentiated along the native unit
velocity curve. Both the placement and sign of the bracket are proved.
This exact short-dependency port of the frozen Chapter 25 calculus
uses the new actual Lie-group models and no historical private closure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch22NativeAdjointDifferential
open Ch22NativeGroupOrbitDerivative Ch22NativeCoadjointAction
  Ch22NativeAdjointBracket Ch22AdjointMixedDeriv Ch22CoadjointInfinitesimalCurve
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The actual local curve in the Lie group with prescribed velocity at its unit. -/
def unitVelocityCurve (X : D) (t : ℝ) : G :=
  let c := chartAt D (1 : G)
  c.symm (c 1 + t • (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)) X)

omit [CompleteSpace D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem unitVelocityCurve_zero (X : D) : unitVelocityCurve (G := G) X 0 = 1 := by
  simp [unitVelocityCurve]

omit [CompleteSpace D] in
theorem unitVelocityCurve_smoothAt (X : D) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (unitVelocityCurve (G := G) X) 0 := by
  let c := chartAt D (1 : G)
  let L : ℝ →L[ℝ] D := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)) X)
  have hc : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (c 1) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1)
      (c.map_source (mem_chart_source D (1 : G)))
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => c 1 + L t) 0 :=
    (contDiff_const.add L.contDiff).contDiffAt
  have hcs : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (c 1 + L 0) := by simpa using hc
  change ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (c.symm ∘ fun t : ℝ => c 1 + L t) 0
  exact hcs.comp 0 hl.contMDiffAt

omit [CompleteSpace D] in
theorem unitVelocityCurve_derivative (X : D) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (unitVelocityCurve (G := G) X) 0 (show ℝ from 1) = X := by
  let c := chartAt D (1 : G)
  let dc : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)
  let L : ℝ →L[ℝ] D := (ContinuousLinearMap.id ℝ ℝ).smulRight (dc X)
  let l : ℝ → D := fun t => c 1 + L t
  have hl : HasFDerivAt l L 0 := L.hasFDerivAt.const_add _
  have h0 : l 0 = c 1 := by simp [l]
  have hc : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm (l 0) := by
    rw [h0]
    exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1)
      (c.map_source (mem_chart_source D (1 : G))) :
        ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (c 1)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (c.symm ∘ l) 0 (show ℝ from 1) = X
  rw [mfderiv_comp 0 hc hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hl.fderiv, h0]
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm (c 1)) (L 1) = X
  have hi₀ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘(ℝ,D)) (x := (1 : G)) (y := (1 : G)) (mem_extChartAt_source (1 : G))
  have hu : range (𝓘(ℝ,D)) = (univ : Set D) := by simp
  rw [hu,mfderivWithin_univ] at hi₀
  have hi : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm (c 1)).comp dc = ContinuousLinearMap.id ℝ D :=
    hi₀
  have hv : L 1 = dc X := by simp [L]
  rw [hv]
  exact DFunLike.congr_fun hi X

omit [CompleteSpace D] in
/-- Pushing Ad_g Y forward by genuine right translation gives the
value of the actual left-invariant field of Y at g. -/
theorem rightTranslation_adjointCLM_eq_leftField (g : G) (Y : D) :
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun b : G => b * g) 1) (adjointCLM (D := D) g Y) =
      leftField (G := G) Y g := by
  let C : G → G := fun b => g * b * g⁻¹
  let R : G → G := fun b => b * g
  let L : G → G := fun b => g * b
  have hC : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ C :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ R := contMDiff_mul_right
  have h₁ : C 1 = 1 := by simp [C]
  have hEq : R ∘ C = L := by funext b; simp [R,C,L,mul_assoc]
  let dR (b : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) R b
  let dC : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) C 1
  have hchain : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (R ∘ C) 1) =
      (dR (C 1)).comp dC :=
    mfderiv_comp 1 (hR.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  rw [hEq, h₁] at hchain
  exact (DFunLike.congr_fun hchain Y).symm

def rightTranslationChartFamily (X : D) (ty : ℝ × D) : D :=
  let c := chartAt D (1 : G)
  c (c.symm ty.2 * unitVelocityCurve X ty.1)

omit [CompleteSpace D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem rightTranslationChartFamily_zero (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    rightTranslationChartFamily (G := G) X (0,y) = y := by
  simp only [rightTranslationChartFamily, unitVelocityCurve_zero, mul_one]
  exact (chartAt D (1 : G)).right_inv hy

omit [CompleteSpace D] in
private theorem rightTranslationChartFamily_smoothAt_of_curve (X : D) {t : ℝ} {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (unitVelocityCurve (G := G) X) t)
    (hz : (chartAt D (1 : G)).symm y * unitVelocityCurve X t ∈ (chartAt D (1 : G)).source) :
    ContDiffAt ℝ ∞ (rightTranslationChartFamily (G := G) X) (t,y) := by
  let c := chartAt D (1 : G)
  have hi : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hy
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × D) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × D → ℝ) (t,y) :=
    (ContinuousLinearMap.fst ℝ ℝ D).contDiff.contDiffAt.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ,ℝ × D) 𝓘(ℝ,D) ∞ (Prod.snd : ℝ × D → D) (t,y) :=
    (ContinuousLinearMap.snd ℝ ℝ D).contDiff.contDiffAt.contMDiffAt
  have hmul := (hi.comp (t,y) hs).mul (hγ.comp (t,y) hf)
  have hc : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c
      (c.symm y * unitVelocityCurve X t) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hz
  exact (hc.comp (t,y) hmul).contDiffAt

omit [CompleteSpace D] in
theorem rightTranslationChartFamily_smoothAt (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    ContDiffAt ℝ ∞ (rightTranslationChartFamily (G := G) X) (0,y) := by
  apply rightTranslationChartFamily_smoothAt_of_curve X hy (unitVelocityCurve_smoothAt X)
  rw [unitVelocityCurve_zero,mul_one]
  exact (chartAt D (1 : G)).map_target hy

def leftFieldUnitCoordinates (X y : D) : D :=
  let c := chartAt D (1 : G)
  let z := c.symm y
  (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c z) (leftField (G := G) X z)

omit [CompleteSpace D] in
theorem rightTranslationChartFamily_velocity (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    localFlowVelocity (rightTranslationChartFamily (G := G) X) y =
      leftFieldUnitCoordinates (G := G) X y := by
  let c := chartAt D (1 : G)
  let z := c.symm y
  let h := rightTranslationChartFamily (G := G) X
  let i : ℝ → ℝ × D := fun t => (ContinuousLinearMap.inl ℝ ℝ D) t + (0,y)
  let L : G → G := fun g => z * g
  let γ := unitVelocityCurve (G := G) X
  have hi : HasFDerivAt i (ContinuousLinearMap.inl ℝ ℝ D) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ D).hasFDerivAt.add_const _
  have hi0 : i 0 = (0,y) := by simp [i]
  have hh : DifferentiableAt ℝ h (i 0) := by
    rw [hi0]; exact (rightTranslationChartFamily_smoothAt (G := G) X hy).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp 0 hi).fderiv
  rw [hi0] at hder
  have hslice : h ∘ i = (c : G → D) ∘ L ∘ γ := by
    funext t
    simp [h, i, L, γ, c, z, rightTranslationChartFamily]
  rw [hslice] at hder
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have hL0 : L (γ 0) = z := by rw [hγ0]; exact mul_one z
  have hg : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) L (γ 0) :=
    contMDiff_mul_left.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c ((L ∘ γ) 0) := by
    change MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c (L (γ 0))
    rw [hL0]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1)
      (c.map_target hy) : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c z).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp 0 hc (hL.comp 0 hg), mfderiv_comp 0 hL hg] at hder
  let dc (q : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c q
  let dL (g : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) L g
  let dγ : ℝ →L[ℝ] D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0
  have hval : dc (L (γ 0)) (dL (γ 0) (dγ 1)) = fderiv ℝ h (0,y) (1,0) :=
    DFunLike.congr_fun hder (1 : ℝ)
  have hdx : dγ 1 = X := unitVelocityCurve_derivative X
  rw [hL0,hγ0,hdx] at hval
  exact hval.symm

omit [CompleteSpace D] in
/-- The chosen chart coefficients really are the vector-field pullback
used by Mathlib's manifold Lie bracket. -/
theorem leftFieldUnitCoordinates_eq_chartPullback (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    VectorField.mpullbackWithin 𝓘(ℝ,D) 𝓘(ℝ,D) (extChartAt 𝓘(ℝ,D) (1 : G)).symm
      (leftField (G := G) X) (range (𝓘(ℝ,D))) y =
        leftFieldUnitCoordinates (G := G) X y := by
  let c := chartAt D (1 : G)
  let ec := extChartAt 𝓘(ℝ,D) (1 : G)
  have he : (ec.symm : D → G) = c.symm := rfl
  have het : y ∈ ec.target := by
    rw [show ec.target = (𝓘(ℝ,D)).symm ⁻¹' (chartAt D (1 : G)).target ∩ range (𝓘(ℝ,D)) from extChartAt_target 𝓘(ℝ,D) (1 : G)]
    exact ⟨hy, mem_range_self y⟩
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,D)) het
  rw [VectorField.mpullbackWithin_apply, hi.inverse_apply_eq]
  rw [he, show range (𝓘(ℝ,D)) = (univ : Set D) by simp, mfderivWithin_univ]
  let z := c.symm y
  let dc (g : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c g
  let di (q : D) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm q
  have hr : c z = y := c.right_inv hy
  have hz : z ∈ ec.source := by
    change z ∈ (extChartAt 𝓘(ℝ,D) (1:G)).source
    rw [extChartAt_source]
    exact c.map_target hy
  have hc₀ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘(ℝ,D)) (x := (1 : G)) (y := z) hz
  rw [show range (𝓘(ℝ,D)) = (univ : Set D) by simp, mfderivWithin_univ] at hc₀
  have hc : (di (c z)).comp (dc z) = ContinuousLinearMap.id ℝ D := hc₀
  rw [hr] at hc
  change leftField (G := G) X z = di y (dc z (leftField (G := G) X z))
  exact (DFunLike.congr_fun hc (leftField (G := G) X z)).symm

omit [CompleteSpace D] in
theorem tangentBracket_eq_coordinateBracket (X Y : D) :
    tangentBracket (G := G) X Y =
      VectorField.lieBracket ℝ (leftFieldUnitCoordinates (G := G) X)
        (leftFieldUnitCoordinates (G := G) Y) (chartAt D (1 : G) 1) := by
  let x := chartAt D (1 : G) 1
  let c := chartAt D (1 : G)
  let ec := extChartAt 𝓘(ℝ,D) (1 : G)
  let W (Z : D) := VectorField.mpullbackWithin 𝓘(ℝ,D) 𝓘(ℝ,D) ec.symm
    (leftField (G := G) Z) (range (𝓘(ℝ,D)))
  let C (Z : D) := leftFieldUnitCoordinates (G := G) Z
  have hw (Z : D) : W Z =ᶠ[𝓝 x] C Z :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source D 1)))
      (fun _ hy => leftFieldUnitCoordinates_eq_chartPullback Z hy)
  unfold tangentBracket VectorField.mlieBracket
  rw [VectorField.mlieBracketWithin_apply]
  let dc : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) ec 1
  change dc.inverse (VectorField.lieBracketWithin ℝ (W X) (W Y)
    ((ec.symm : D → G) ⁻¹' univ ∩ range (𝓘(ℝ,D))) x) = _
  have hd : dc = ContinuousLinearMap.id ℝ D := mfderiv_extChartAt_self (I := 𝓘(ℝ,D)) (x := (1 : G))
  rw [hd, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
  simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_univ,
    VectorField.lieBracketWithin_univ]
  unfold VectorField.lieBracket
  rw [(hw X).eq_of_nhds, (hw Y).eq_of_nhds, (hw X).fderiv_eq, (hw Y).fderiv_eq]

omit [CompleteSpace D] in
theorem rightTranslationChartFamily_pushforward_eventuallyEq (X Y : D) :
    let c := chartAt D (1 : G)
    let x := c 1
    let h := rightTranslationChartFamily (G := G) X
    let γ := unitVelocityCurve (G := G) X
    (fun t : ℝ => fderiv ℝ h (t,x) (0,adjointCLM (D := D) (γ t) Y)) =ᶠ[𝓝 0]
      (fun t => leftFieldUnitCoordinates (G := G) Y (h (t,x))) := by
  let c := chartAt D (1 : G)
  let x := c 1
  let h := rightTranslationChartFamily (G := G) X
  let γ := unitVelocityCurve (G := G) X
  have h₁ : (1 : G) ∈ c.source := mem_chart_source D 1
  have hx : x ∈ c.target := c.map_source h₁
  have hi₁ : c.symm x = 1 := c.left_inv h₁
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have hg : ContinuousAt γ 0 := (unitVelocityCurve_smoothAt X).continuousAt
  have hu : c.source ∈ 𝓝 (γ 0) := c.open_source.mem_nhds (by rw [hγ0]; exact h₁)
  let L : ℝ →L[ℝ] D := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)) X)
  let l : ℝ → D := fun t => x + L t
  have hL : ContDiff ℝ ∞ l := contDiff_const.add L.contDiff
  have hlt : l 0 ∈ c.target := by simpa [l] using hx
  filter_upwards [hg hu, hL.continuous.continuousAt (c.open_target.mem_nhds hlt)] with t ht hct
  let g := γ t
  let R : G → G := fun z => z * g
  have hgs : g ∈ c.source := ht
  have hRx : R (c.symm x) = g := by
    change c.symm x * g = g
    rw [hi₁,one_mul]
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ t := by
    change ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (c.symm ∘ l) t
    exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hct :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (l t)).comp t hL.contDiffAt.contMDiffAt
  let j : D → ℝ × D := fun q => (ContinuousLinearMap.inr ℝ ℝ D) q + (t,0)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ D) x :=
    (ContinuousLinearMap.inr ℝ ℝ D).hasFDerivAt.add_const _
  have hjx : j x = (t,x) := by simp [j]
  have hh : DifferentiableAt ℝ h (j x) := by
    rw [hjx]
    exact (rightTranslationChartFamily_smoothAt_of_curve X hx hγ (by
      change R (c.symm x) ∈ c.source; rw [hRx]; exact hgs)).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp x hj).fderiv
  rw [hjx] at hder
  let i : D → G := c.symm
  let k : G → D := c
  have hslice : h ∘ j = k ∘ R ∘ i := by
    funext q
    simp [h, j, k, R, i, c, g, γ, rightTranslationChartFamily]
  rw [hslice] at hder
  have hi : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) i x :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hx :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ i x).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) R (i x) :=
    contMDiff_mul_right.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hk : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) k ((R ∘ i) x) := by
    change MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) k (R (c.symm x))
    rw [hRx]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hgs :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ k g).mdifferentiableAt (by simp)
  let dk (z : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) k z
  let dR (z : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) R z
  let di : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) i x
  have hcf : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (R ∘ i) x) = (dR (i x)).comp di :=
    mfderiv_comp x hR hi
  have hck : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (k ∘ R ∘ i) x) =
      (dk (R (i x))).comp (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (R ∘ i) x) :=
    mfderiv_comp x hk (hR.comp x hi)
  rw [hcf, mfderiv_eq_fderiv] at hck
  let a : D := adjointCLM (D := D) g Y
  have hv : dk (R (c.symm x)) (dR (c.symm x) (di a)) = fderiv ℝ h (t,x) (0,a) :=
    DFunLike.congr_fun (hck.symm.trans hder) a
  have hid : di = ContinuousLinearMap.id ℝ D := by
    have hdi : (show D →L[ℝ] D from mfderivWithin 𝓘(ℝ,D) 𝓘(ℝ,D)
        (extChartAt 𝓘(ℝ,D) (1 : G)).symm (range (𝓘(ℝ,D))) x) =
        ContinuousLinearMap.id ℝ D :=
      mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,D)) (x := (1 : G))
    have hr : range (𝓘(ℝ,D)) = (univ : Set D) := by simp
    rw [hr, mfderivWithin_univ] at hdi
    exact hdi
  have hRAd : dR 1 a = leftField (G := G) Y g :=
    rightTranslation_adjointCLM_eq_leftField g Y
  rw [hRx, hi₁, hid, ContinuousLinearMap.id_apply, hRAd] at hv
  have hht : h (t,x) = c g := by change c (c.symm x * g) = c g; rw [hi₁,one_mul]
  change fderiv ℝ h (t,x) (0,a) = leftFieldUnitCoordinates (G := G) Y (h (t,x))
  rw [← hv, hht]
  have hhg : c.symm (c g) = g := c.left_inv hgs
  change dk g (leftField (G := G) Y g) =
    dk (c.symm (c g)) (leftField (G := G) Y (c.symm (c g)))
  rw [hhg]

omit [CompleteSpace D] in
/-- Given the actual scalar-curve derivative of the adjoint on Y,
its value is the genuine manifold bracket. -/
theorem adjoint_eval_derivative_eq_tangentBracket (X Y Y' : D)
    (ha : HasDerivAt (fun t => adjointCLM (D := D) (unitVelocityCurve (G := G) X t) Y) Y' 0) :
    Y' = tangentBracket (G := G) X Y := by
  let c := chartAt D (1 : G)
  let x := c 1
  let h := rightTranslationChartFamily (G := G) X
  let γ := unitVelocityCurve (G := G) X
  let W := leftFieldUnitCoordinates (G := G) Y
  let V := leftFieldUnitCoordinates (G := G) X
  let a : ℝ → D := fun t => adjointCLM (D := D) (γ t) Y
  have h₁ : (1 : G) ∈ c.source := mem_chart_source D 1
  have hx : x ∈ c.target := c.map_source h₁
  have hN := c.open_target.mem_nhds hx
  have h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem hN (fun _ hz => rightTranslationChartFamily_zero (G := G) X hz)
  have hV : localFlowVelocity h =ᶠ[𝓝 x] V :=
    Filter.eventuallyEq_of_mem hN (fun _ hz => rightTranslationChartFamily_velocity (G := G) X hz)
  have hW : DifferentiableAt ℝ W x := by
    let hy := rightTranslationChartFamily (G := G) Y
    have he : localFlowVelocity hy =ᶠ[𝓝 x] W :=
      Filter.eventuallyEq_of_mem hN (fun _ hz => rightTranslationChartFamily_velocity (G := G) Y hz)
    let ev : ((ℝ × D) →L[ℝ] D) →L[ℝ] D := ContinuousLinearMap.apply ℝ D ((1,0) : ℝ × D)
    have hdiff := ((rightTranslationChartFamily_smoothAt (G := G) Y hx).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ (fun z : D => fderiv ℝ hy (0,z)) x :=
      hdiff.comp x (ContinuousLinearMap.inr ℝ ℝ D).differentiableAt
    have hh : DifferentiableAt ℝ (localFlowVelocity hy) x := ev.differentiableAt.comp x hD
    exact hh.congr_of_eventuallyEq he.symm
  have hAY : a 0 = Y := by
    have hγ : γ 0 = 1 := unitVelocityCurve_zero X
    change adjointCLM (D := D) (γ 0) Y = Y
    rw [hγ]
    rw [adjointCLM_one]
    rfl
  have hWY : W x = Y := by
    let dc (q : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c q
    change dc (c.symm x) (leftField (G := G) Y (c.symm x)) = Y
    rw [show c.symm x = 1 from c.left_inv h₁]
    have hd : dc 1 = ContinuousLinearMap.id ℝ D :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ,D)) (x := (1 : G))
    rw [hd, ContinuousLinearMap.id_apply]
    change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun z : G => 1*z) 1) Y = Y
    have hf : (fun z : G => 1 * z) = id := by funext z; simp
    rw [hf, mfderiv_id]
    rfl
  have hd := transportedVector_derivative_eq_coordinateBracket h x W a _
    (rightTranslationChartFamily_smoothAt (G := G) X hx) h0 hW
    ha (hAY.trans hWY.symm)
    (rightTranslationChartFamily_pushforward_eventuallyEq (G := G) X Y)
  rw [hV.eq_of_nhds, hV.fderiv_eq] at hd
  rw [tangentBracket_eq_coordinateBracket]
  exact hd

omit [CompleteSpace D] in
/-- HW17(1): the actual adjoint operator curve has the derivative
Y ↦ [X,Y] on every Y at an original smooth curve of velocity X. -/
theorem adjoint_operator_derivative_at_unit (X : D) :
    ∃ dA : D →L[ℝ] D,
      HasDerivAt (fun t => adjointCLM (D := D) (unitVelocityCurve (G := G) X t)) dA 0 ∧
      ∀ Y : D, dA Y = tangentBracket (G := G) X Y := by
  let γ := unitVelocityCurve (G := G) X
  let A : ℝ → D →L[ℝ] D := fun t => adjointCLM (D := D) (γ t)
  have hM : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D →L[ℝ] D) ∞ A 0 :=
    (adjointCLM_contMDiff (D := D) (γ 0)).comp 0 (unitVelocityCurve_smoothAt X)
  have hA : DifferentiableAt ℝ A 0 := hM.contDiffAt.differentiableAt (by simp)
  let dA := fderiv ℝ A 0 (1 : ℝ)
  have hA' : HasDerivAt A dA 0 := hA.hasDerivAt
  refine ⟨dA,hA',?_⟩
  intro Y
  have ha : HasDerivAt (fun t => A t Y) (dA Y) 0 :=
    (ContinuousLinearMap.apply ℝ D Y).hasFDerivAt.comp_hasDerivAt 0 hA'
  exact adjoint_eval_derivative_eq_tangentBracket X Y (dA Y) ha


omit [CompleteSpace D] in
/-- Actual inverse group element induces the inverse of actual tangent conjugation. -/
theorem coadjoint_eq_inverse_adjoint (g : G) (ξ : D →L[ℝ] ℝ) :
    coadjoint g ξ = ξ.comp (adjointContinuous (D := D) g).symm.toContinuousLinearMap := by
  let A := adjointContinuous (D := D) g
  have H := adjointCLM_mul (D := D) g⁻¹ g
  rw [inv_mul_cancel,adjointCLM_one] at H
  ext Y
  have h := congrArg (fun L : D →L[ℝ] D => L (A.symm Y)) H
  change A.symm Y = adjointCLM g⁻¹ (A (A.symm Y)) at h
  rw [A.apply_symm_apply] at h
  change ξ (adjointCLM g⁻¹ Y) = ξ (A.symm Y)
  exact congrArg ξ h.symm

/-- HW17(2): differentiating the genuine smooth coadjoint action at the
unit gives the printed sign and actual tangent bracket. No assumed
infinitesimal coadjoint representation or formal orbit tangent. -/
theorem coadjoint_unit_curve_derivative (ξ : D →L[ℝ] ℝ) (X Y : D) :
    deriv (fun t => coadjoint (unitVelocityCurve (G := G) X t) ξ) 0 Y =
      ξ (tangentBracket (G := G) Y X) := by
  let γ := unitVelocityCurve (G := G) X
  let A := fun t => adjointContinuous (D := D) (γ t)
  obtain ⟨dA,hDA,hT⟩ := adjoint_operator_derivative_at_unit (G := G) X
  have h0 : (A 0).toContinuousLinearMap = 1 := by
    change adjointCLM (D := D) (γ 0) = 1
    rw [show γ 0 = (1 : G) from unitVelocityCurve_zero X,adjointCLM_one]
    rfl
  have he : (fun t => coadjoint (γ t) ξ) = dualOrbitCurve ξ A :=
    funext fun t => coadjoint_eq_inverse_adjoint (γ t) ξ
  change deriv (fun t => coadjoint (γ t) ξ) 0 Y = _
  rw [he]
  exact infinitesimal_coadjoint_formula ξ A dA h0 hDA (tangentBracket (G := G)) X hT
    (fun Z => tangentBracket_skew (G := G) Z X) Y

end CannasHarness.Smooth.Ch22NativeAdjointDifferential

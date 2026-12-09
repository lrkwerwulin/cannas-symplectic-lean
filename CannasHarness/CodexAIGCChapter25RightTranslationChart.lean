import CannasHarness.CodexAIGCChapter25AdjointTranslation

/-! §25.2, physical PDF165:b005(a): the literal right-translation family
in the unit chart and its genuine left-invariant coordinate velocity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

def rightTranslationChartFamily (X : D) (ty : ℝ × D) : D :=
  let c := chartAt D (1 : G)
  c (c.symm ty.2 * unitVelocityCurve X ty.1)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem rightTranslationChartFamily_zero (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    rightTranslationChartFamily (G := G) X (0,y) = y := by
  simp only [rightTranslationChartFamily, unitVelocityCurve_zero, mul_one]
  exact (chartAt D (1 : G)).right_inv hy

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

theorem rightTranslationChartFamily_smoothAt (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    ContDiffAt ℝ ∞ (rightTranslationChartFamily (G := G) X) (0,y) := by
  apply rightTranslationChartFamily_smoothAt_of_curve X hy (unitVelocityCurve_smoothAt X)
  rw [unitVelocityCurve_zero,mul_one]
  exact (chartAt D (1 : G)).map_target hy

def leftInvariantFieldUnitCoordinates (X y : D) : D :=
  let c := chartAt D (1 : G)
  let z := c.symm y
  (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c z) (leftInvariantField (G := G) X z)

theorem rightTranslationChartFamily_velocity (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    localFlowVelocity (rightTranslationChartFamily (G := G) X) y =
      leftInvariantFieldUnitCoordinates (G := G) X y := by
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

#print axioms rightTranslationChartFamily_zero
#print axioms rightTranslationChartFamily_smoothAt
#print axioms rightTranslationChartFamily_velocity
/-- The chosen chart coefficients really are the vector-field pullback
used by Mathlib's manifold Lie bracket. -/
theorem leftInvariantFieldUnitCoordinates_eq_chartPullback (X : D) {y : D}
    (hy : y ∈ (chartAt D (1 : G)).target) :
    VectorField.mpullbackWithin 𝓘(ℝ,D) 𝓘(ℝ,D) (extChartAt 𝓘(ℝ,D) (1 : G)).symm
      (leftInvariantField (G := G) X) (range (𝓘(ℝ,D))) y =
        leftInvariantFieldUnitCoordinates (G := G) X y := by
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
  have hc : (di (c z)).comp (dc z) = ContinuousLinearMap.id ℝ D :=
    Ch15ChartNaturality.chartInverse_forwardDeriv (1 : G) z (c.map_target hy)
  rw [hr] at hc
  change leftInvariantField (G := G) X z = di y (dc z (leftInvariantField (G := G) X z))
  exact (DFunLike.congr_fun hc (leftInvariantField (G := G) X z)).symm

theorem lieBracketAtUnit_eq_coordinateBracket (X Y : D) :
    lieBracketAtUnit (G := G) X Y =
      VectorField.lieBracket ℝ (leftInvariantFieldUnitCoordinates (G := G) X)
        (leftInvariantFieldUnitCoordinates (G := G) Y) (chartAt D (1 : G) 1) := by
  let x := chartAt D (1 : G) 1
  let c := chartAt D (1 : G)
  let ec := extChartAt 𝓘(ℝ,D) (1 : G)
  let W (Z : D) := VectorField.mpullbackWithin 𝓘(ℝ,D) 𝓘(ℝ,D) ec.symm
    (leftInvariantField (G := G) Z) (range (𝓘(ℝ,D)))
  let C (Z : D) := leftInvariantFieldUnitCoordinates (G := G) Z
  have hw (Z : D) : W Z =ᶠ[𝓝 x] C Z :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source D 1)))
      (fun _ hy => leftInvariantFieldUnitCoordinates_eq_chartPullback Z hy)
  unfold lieBracketAtUnit VectorField.mlieBracket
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

#print axioms leftInvariantFieldUnitCoordinates_eq_chartPullback
#print axioms lieBracketAtUnit_eq_coordinateBracket
theorem rightTranslationChartFamily_pushforward_eventuallyEq (X Y : D) :
    let c := chartAt D (1 : G)
    let x := c 1
    let h := rightTranslationChartFamily (G := G) X
    let γ := unitVelocityCurve (G := G) X
    (fun t : ℝ => fderiv ℝ h (t,x) (0,adjointCLM (D := D) (γ t) Y)) =ᶠ[𝓝 0]
      (fun t => leftInvariantFieldUnitCoordinates (G := G) Y (h (t,x))) := by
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
  have hRAd : dR 1 a = leftInvariantField (G := G) Y g :=
    rightTranslation_adjointCLM_eq_leftInvariantField g Y
  rw [hRx, hi₁, hid, ContinuousLinearMap.id_apply, hRAd] at hv
  have hht : h (t,x) = c g := by change c (c.symm x * g) = c g; rw [hi₁,one_mul]
  change fderiv ℝ h (t,x) (0,a) = leftInvariantFieldUnitCoordinates (G := G) Y (h (t,x))
  rw [← hv, hht]
  have hhg : c.symm (c g) = g := c.left_inv hgs
  change dk g (leftInvariantField (G := G) Y g) =
    dk (c.symm (c g)) (leftInvariantField (G := G) Y (c.symm (c g)))
  rw [hhg]

#print axioms rightTranslationChartFamily_pushforward_eventuallyEq
/-- Sign-sensitive identification of the genuine adjoint differential
with the bracket of the actual left-invariant vector fields. -/
theorem connectionAdjointDifferential_eq_lieBracketAtUnit (X Y : D) :
    connectionAdjointDifferential (G := G) X Y = lieBracketAtUnit (G := G) X Y := by
  let c := chartAt D (1 : G)
  let x := c 1
  let h := rightTranslationChartFamily (G := G) X
  let γ := unitVelocityCurve (G := G) X
  let W := leftInvariantFieldUnitCoordinates (G := G) Y
  let V := leftInvariantFieldUnitCoordinates (G := G) X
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
    have hf : (fun z : G => 1 * z * (1 : G)⁻¹) = id := by funext z; simp
    unfold adjointCLM
    rw [hf, mfderiv_id]
    rfl
  have hWY : W x = Y := by
    let dc (q : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c q
    change dc (c.symm x) (leftInvariantField (G := G) Y (c.symm x)) = Y
    rw [show c.symm x = 1 from c.left_inv h₁]
    have hd : dc 1 = ContinuousLinearMap.id ℝ D :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ,D)) (x := (1 : G))
    rw [hd, ContinuousLinearMap.id_apply]
    unfold leftInvariantField
    have hf : (fun z : G => 1 * z) = id := by funext z; simp
    rw [hf, mfderiv_id]
    rfl
  have hd := transportedVector_derivative_eq_coordinateBracket h x W a _
    (rightTranslationChartFamily_smoothAt (G := G) X hx) h0 hW
    (connectionAdjoint_curve_eval_hasDerivAt (G := G) X Y) (hAY.trans hWY.symm)
    (rightTranslationChartFamily_pushforward_eventuallyEq (G := G) X Y)
  rw [hV.eq_of_nhds, hV.fderiv_eq] at hd
  rw [lieBracketAtUnit_eq_coordinateBracket]
  exact hd

open Ch25ConnectionAffine in
theorem exteriorDerivative_fundamental_pair_eq_lieBracketAtUnit
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) (X Y : D) :
    exteriorDerivative A.1 p ![ψ.fundamental X p,ψ.fundamental Y p] =
      lieBracketAtUnit (G := G) X Y := by
  rw [exteriorDerivative_fundamental_pair_eq_adjointDifferential,
    connectionAdjointDifferential_eq_lieBracketAtUnit]

#print axioms connectionAdjointDifferential_eq_lieBracketAtUnit
#print axioms exteriorDerivative_fundamental_pair_eq_lieBracketAtUnit
end CannasHarness.Smooth.Ch25Curvature

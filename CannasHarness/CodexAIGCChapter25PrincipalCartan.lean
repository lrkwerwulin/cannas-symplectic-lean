import CannasHarness.CodexAIGCChapter25LocalCartan
import CannasHarness.CodexAIGCUnnumbered25SmoothCurvature

/-! §25.2, physical PDF165:b005: native principal-action coordinates
and normalized contraction for the local Cartan formula. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual local curve in the Lie group with prescribed velocity at its unit. -/
def unitVelocityCurve (X : D) (t : ℝ) : G :=
  let c := chartAt D (1 : G)
  c.symm (c 1 + t • (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)) X)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem unitVelocityCurve_zero (X : D) : unitVelocityCurve (G := G) X 0 = 1 := by
  simp [unitVelocityCurve]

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
  have hi := Ch15ChartNaturality.chartInverse_forwardDeriv (1 : G) 1 (mem_chart_source D 1)
  have hv : L 1 = dc X := by simp [L]
  rw [hv]
  exact DFunLike.congr_fun hi X

/-- The actual chart-local family obtained by applying the genuine action. -/
def principalCartanFamily (ψ : SmoothAction D G E M) (p : M) (X : D) (ty : ℝ × E) : E :=
  let e := chartAt E p
  e (ψ.action (unitVelocityCurve X ty.1) (e.symm ty.2))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalCartanFamily_zero (ψ : SmoothAction D G E M) (p : M) (X : D)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    principalCartanFamily ψ p X (0,y) = y := by
  simp only [principalCartanFamily, unitVelocityCurve_zero, ψ.one]
  exact (chartAt E p).right_inv hy

theorem principalCartanFamily_smoothAt (ψ : SmoothAction D G E M) (p : M) (X : D)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (principalCartanFamily ψ p X) (0,y) := by
  let e := chartAt E p
  let U : ℝ × E → M := fun ty => ψ.action (unitVelocityCurve X ty.1) (e.symm ty.2)
  have hei : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (U (0,y)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (by
      change ψ.action (unitVelocityCurve X 0) (e.symm y) ∈ e.source
      rw [unitVelocityCurve_zero, ψ.one]; exact e.map_target hy)
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × E → ℝ) (0,y) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (Prod.snd : ℝ × E → E) (0,y) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have hpair : ContMDiffAt 𝓘(ℝ,ℝ × E) (𝓘(ℝ,D).prod 𝓘(ℝ,E)) ∞
      (fun ty : ℝ × E => (unitVelocityCurve X ty.1, e.symm ty.2)) (0,y) :=
    ((unitVelocityCurve_smoothAt (G := G) X).comp (0,y) hf).prodMk (hei.comp (0,y) hs)
  exact (he.comp (0,y) (ψ.smooth.contMDiffAt.comp (0,y) hpair)).contDiffAt

theorem principalCartanFamily_velocity (ψ : SmoothAction D G E M) (p : M) (X : D)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    localFlowVelocity (principalCartanFamily ψ p X) y = fundamentalInChart ψ p y X := by
  let e := chartAt E p
  let z := e.symm y
  let h := principalCartanFamily ψ p X
  let i : ℝ → ℝ × E := fun t => (ContinuousLinearMap.inl ℝ ℝ E) t + (0,y)
  let orb : G → M := fun g => ψ.action g z
  let γ := unitVelocityCurve (G := G) X
  have hi : HasFDerivAt i (ContinuousLinearMap.inl ℝ ℝ E) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt.add_const _
  have hi0 : i 0 = (0,y) := by simp [i]
  have hh : DifferentiableAt ℝ h (i 0) := by
    rw [hi0]
    exact (principalCartanFamily_smoothAt ψ p X hy).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp 0 hi).fderiv
  rw [hi0] at hder
  have hslice : h ∘ i = (e : M → E) ∘ orb ∘ γ := by
    funext t
    simp [h, i, orb, γ, e, z, principalCartanFamily]
  rw [hslice] at hder
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have ho0 : orb (γ 0) = z := by rw [hγ0]; exact ψ.one z
  have hg : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) orb (γ 0) :=
    ((orbit_map_contMDiff ψ z).contMDiffAt).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e ((orb ∘ γ) 0) := by
    change MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (orb (γ 0))
    rw [ho0]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (e.map_target hy) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e z).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp 0 he (ho.comp 0 hg), mfderiv_comp 0 ho hg] at hder
  let de (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  let dO (g : G) : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) orb g
  let dγ : ℝ →L[ℝ] D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0
  have hval : de (orb (γ 0)) (dO (γ 0) (dγ 1)) = fderiv ℝ h (0,y) (1,0) :=
    DFunLike.congr_fun hder (1 : ℝ)
  have hdx : dγ 1 = X := unitVelocityCurve_derivative X
  rw [ho0, hγ0, hdx] at hval
  exact hval.symm

theorem principalCartanFamily_normalized (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (X : D) {y : E} (hy : y ∈ (chartAt E p).target) :
    A.1.inChart p y (localFlowVelocity (principalCartanFamily ψ p X) y) = X := by
  rw [principalCartanFamily_velocity ψ p X hy]
  let e := chartAt E p
  let z := e.symm y
  let w := ψ.fundamental X z
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e z
  have h := Ch15ChartNaturality.chartInverse_forwardDeriv p z (e.map_target hy)
  change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e z)).comp de = _ at h
  rw [show e z = y from e.right_inv hy] at h
  change A.1 z (di (de w)) = X
  have hw : di (de w) = w := DFunLike.congr_fun h w
  rw [hw]
  exact A.2.vertical X z

/-- The evaluated Cartan derivative for the genuine action chart, with
the normalization term eliminated using its equality on a neighborhood. -/
theorem principalCartanFamily_pullback_hasDerivAt (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (p : M) (X : D) {y : E} (hy : y ∈ (chartAt E p).target)
    (v : E) :
    let h := principalCartanFamily ψ p X
    HasDerivAt (fun t : ℝ => A.1.inChart p (h (t,y)) (fderiv ℝ h (t,y) (0,v)))
      (extDeriv (lieFormInChart (lieOneAsForm A.1) p) y
        ![fundamentalInChart ψ p y X,v]) 0 := by
  let h := principalCartanFamily ψ p X
  have hnh := (chartAt E p).open_target.mem_nhds hy
  have h0 : (fun z => h (0,z)) =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem hnh (fun _ hz => principalCartanFamily_zero ψ p X hz)
  have hN : (fun z => A.1.inChart p z (localFlowVelocity h z)) =ᶠ[𝓝 y] (fun _ => X) :=
    Filter.eventuallyEq_of_mem hnh (fun _ hz => principalCartanFamily_normalized ψ A p X hz)
  have hA : DifferentiableAt ℝ (A.1.inChart p) y :=
    ((A.2.smooth p).contDiffAt hnh).differentiableAt (by simp)
  have hd := localFlow_pullbackOneForm_Cartan_hasDerivAt h y v
    (principalCartanFamily_smoothAt ψ p X hy) h0 (A.1.inChart p) hA
  have hz : fderiv ℝ (fun _ : E => X) y v = 0 := by simp
  rw [hN.fderiv_eq, hz, add_zero,
    principalCartanFamily_velocity ψ p X hy] at hd
  have he : lieFormInChart (lieOneAsForm A.1) p =
      (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A.1.inChart p z)) :=
    funext (lieOneInChart_eval A.1 p)
  rw [he]
  exact hd

#print axioms unitVelocityCurve_zero
#print axioms unitVelocityCurve_smoothAt
#print axioms unitVelocityCurve_derivative
#print axioms principalCartanFamily_zero
#print axioms principalCartanFamily_smoothAt
#print axioms principalCartanFamily_velocity
#print axioms principalCartanFamily_normalized
#print axioms principalCartanFamily_pullback_hasDerivAt

end CannasHarness.Smooth.Ch25Curvature

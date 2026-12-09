import CannasHarness.CodexAIGCChapter25StructureConstants

/-! §25.4, physical PDF167:b002–004: actual covariant differential of
a smooth Ad-equivariant gauge parameter and its horizontal property. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameter_derivative_fundamental
    (ψ : SmoothAction D G E M) (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (p : M) (X : D) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p) (ψ.fundamental X p) =
      lieBracketAtUnit (G := G) X (ξ p) := by
  let γ := unitVelocityCurve (G := G) X
  let O : G → M := fun g => ψ.action g p
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have hO0 : O (γ 0) = p := by rw [hγ0]; exact ψ.one p
  have hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have hO : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) O (γ 0) :=
    (orbit_map_contMDiff ψ p).mdifferentiableAt (by simp)
  have hξ' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D) ξ ((O ∘ γ) 0) :=
    hξ.mdifferentiableAt (by simp)
  let dξ (q : M) : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ q
  let dO (g : G) : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O g
  let dγ : ℝ →L[ℝ] D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0
  have hf : fderiv ℝ (ξ ∘ O ∘ γ) 0 = (dξ (O (γ 0))).comp ((dO (γ 0)).comp dγ) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp 0 hξ' (hO.comp 0 hγ), mfderiv_comp 0 hO hγ]
    rfl
  have hX : dγ 1 = X := unitVelocityCurve_derivative X
  have hval : fderiv ℝ (ξ ∘ O ∘ γ) 0 1 = dξ (O (γ 0)) (dO (γ 0) (dγ 1)) :=
    DFunLike.congr_fun hf (1 : ℝ)
  rw [hO0,hγ0,hX] at hval
  have hEq : (ξ ∘ O ∘ γ) = fun t => adjointCLM (D := D) (γ t) (ξ p) :=
    funext (fun t => hAd (γ t) p)
  rw [hEq, (connectionAdjoint_curve_eval_hasDerivAt (G := G) X (ξ p)).hasFDerivAt.fderiv]
    at hval
  rw [← connectionAdjointDifferential_eq_lieBracketAtUnit]
  have hval' : (1 : ℝ) • connectionAdjointDifferential (G := G) X (ξ p) = dξ p (dO 1 X) := hval
  change dξ p (dO 1 X) = _
  simpa only [one_smul] using hval'.symm

/-- For the book's left action and Ad-equivariant parameters, the
horizontal differential is dξ − [A,ξ], equivalently dξ + [ξ,A]. -/
def gaugeParameterCovariantDifferential
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D) :
    LieValuedOneForm E M D :=
  fun p => (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p) -
    ((connectionAdjointDifferential (G := G)).flip (ξ p)).comp (show E →L[ℝ] D from A.1 p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameterCovariantDifferential_eq_horizontal
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (p : M) (v : E) :
    gaugeParameterCovariantDifferential ψ A ξ p v =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p) (horizontalProjection ψ A.1 p v) := by
  let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p
  let a : D := A.1 p v
  change dξ v - connectionAdjointDifferential (G := G) a (ξ p) = dξ (horizontalProjection ψ A.1 p v)
  rw [horizontalProjection_apply, map_sub, connectionAdjointDifferential_eq_lieBracketAtUnit]
  exact congrArg (fun w : D => dξ v - w) (gaugeParameter_derivative_fundamental ψ ξ hξ hAd p a).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameterCovariantDifferential_fundamental_zero
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (p : M) (X : D) :
    gaugeParameterCovariantDifferential ψ A ξ p (ψ.fundamental X p) = 0 := by
  rw [gaugeParameterCovariantDifferential_eq_horizontal ψ A ξ hξ hAd,
    horizontalProjection_fundamental]
  exact (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p).map_zero

#print axioms gaugeParameter_derivative_fundamental
#print axioms gaugeParameterCovariantDifferential_eq_horizontal
#print axioms gaugeParameterCovariantDifferential_fundamental_zero
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameterCovariantDifferential_equivariant
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (g : G) (p : M) (v : E) :
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    gaugeParameterCovariantDifferential ψ A ξ (ψ.action g p) (dg v) =
      adjointCLM (D := D) g (gaugeParameterCovariantDifferential ψ A ξ p v) := by
  let k := ψ.action g
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k p
  let Ad := adjointCLM (D := D) g
  let dξ (q : M) : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ q
  let H := horizontalProjection ψ A.1 p
  intro dg'
  change gaugeParameterCovariantDifferential ψ A ξ (k p) (dg v) =
    Ad (gaugeParameterCovariantDifferential ψ A ξ p v)
  rw [gaugeParameterCovariantDifferential_eq_horizontal ψ A ξ hξ hAd,
    gaugeParameterCovariantDifferential_eq_horizontal ψ A ξ hξ hAd]
  change dξ (k p) (horizontalProjection ψ A.1 (k p) (dg v)) = Ad (dξ p (H v))
  have hh : dg (H v) = horizontalProjection ψ A.1 (k p) (dg v) :=
    action_transport_horizontal ψ g A p v
  rw [← hh]
  have he : ξ ∘ k = Ad ∘ ξ := funext (hAd g)
  have hk : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) k p :=
    (action_map_contMDiff ψ g).mdifferentiableAt (by simp)
  have hl : (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (ξ ∘ k) p) = (dξ (k p)).comp dg :=
    mfderiv_comp p (hξ.mdifferentiableAt (by simp)) hk
  have hr : (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (Ad ∘ ξ) p) = Ad.comp (dξ p) := by
    rw [mfderiv_comp p Ad.differentiableAt.mdifferentiableAt (hξ.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, Ad.fderiv]
    rfl
  rw [he] at hl
  exact DFunLike.congr_fun (hl.symm.trans hr) (H v)

theorem gaugeParameterCovariantDifferential_smoothInChart
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (p : M) :
    ContDiffOn ℝ ∞ ((gaugeParameterCovariantDifferential ψ A ξ).inChart p) (chartAt E p).target := by
  let e := chartAt E p
  let f : E → D := ξ ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f e.target := by
    intro y hy
    have hI : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    exact (hξ.contMDiffAt.comp y hI).contDiffAt.contDiffWithinAt
  have hder : ContDiffOn ℝ ∞ (fderivWithin ℝ f e.target) e.target :=
    hf.fderivWithin e.open_target.uniqueDiffOn (by rw [ENat.coe_top_add_one])
  have hs := hder.clm_comp (horizontalInChart_smooth ψ A p)
  apply hs.congr
  intro y hy
  let z := e.symm y
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ z
  have hI : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have hdc : fderivWithin ℝ f e.target y = dξ.comp di := by
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy), ← mfderiv_eq_fderiv]
    exact mfderiv_comp y (hξ.mdifferentiableAt (by simp)) (hI.mdifferentiableAt (by simp))
  ext v
  change gaugeParameterCovariantDifferential ψ A ξ z (di v) =
    fderivWithin ℝ f e.target y (horizontalInChart ψ A.1 p y v)
  rw [hdc, gaugeParameterCovariantDifferential_eq_horizontal ψ A ξ hξ hAd]
  change dξ (horizontalProjection ψ A.1 z (di v)) = dξ (di (horizontalInChart ψ A.1 p y v))
  exact congrArg dξ (horizontalInChart_comm ψ A.1 p hy v)

def gaugeParameterCovariantDifferenceForm
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    differenceForms ψ :=
  ⟨gaugeParameterCovariantDifferential ψ A ξ,
    gaugeParameterCovariantDifferential_smoothInChart ψ A ξ hξ hAd,
    gaugeParameterCovariantDifferential_equivariant ψ A ξ hξ hAd,
    fun X p => gaugeParameterCovariantDifferential_fundamental_zero ψ A ξ hξ hAd p X⟩

#print axioms gaugeParameterCovariantDifferential_equivariant
#print axioms gaugeParameterCovariantDifferential_smoothInChart
#print axioms gaugeParameterCovariantDifferenceForm
end CannasHarness.Smooth.Ch25Curvature

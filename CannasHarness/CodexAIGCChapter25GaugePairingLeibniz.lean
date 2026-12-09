import CannasHarness.CodexAIGCChapter25GaugeScalarPairing
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality

/-! §25.4, physical PDF167:b002–004: true scalar Leibniz rule for
the descended one-form used in the nonabelian covariant Stokes argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25InvariantWedge

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem localGaugePairing_extDeriv_eval
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : E → D) (a : E → E →L[ℝ] D) (x u v : E)
    (hξ : DifferentiableAt ℝ ξ x) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      ((κ (ξ z)).comp (a z))) x ![u,v] =
      (κ (fderiv ℝ ξ x u) (a x v) - κ (fderiv ℝ ξ x v) (a x u)) +
        κ (ξ x) (extDeriv (fun z =>
          ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (a z)) x ![u,v]) := by
  let Q : E → E →L[ℝ] ℝ := fun z => (κ (ξ z)).comp (a z)
  have hK : DifferentiableAt ℝ (fun z => κ (ξ z)) x := κ.differentiableAt.comp x hξ
  have hQ : DifferentiableAt ℝ Q x :=
    hK.clm_comp ha
  have hdK : fderiv ℝ (fun z => κ (ξ z)) x = κ.comp (fderiv ℝ ξ x) :=
    (κ.hasFDerivAt.comp x hξ.hasFDerivAt).fderiv
  have hev (w : E) : fderiv ℝ (fun z => a z w) x =
      (ContinuousLinearMap.apply ℝ D w).comp (fderiv ℝ a x) :=
    ((ContinuousLinearMap.apply ℝ D w).hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have hd (w r : E) : fderiv ℝ Q x r w =
      κ (fderiv ℝ ξ x r) (a x w) + κ (ξ x) (fderiv ℝ a x r w) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ w
    have h₁ : fderiv ℝ (fun z => Q z w) x r = fderiv ℝ Q x r w :=
      DFunLike.congr_fun (ev.hasFDerivAt.comp x hQ.hasFDerivAt).fderiv r
    have haw : DifferentiableAt ℝ (fun z => a z w) x :=
      (ContinuousLinearMap.apply ℝ D w).differentiableAt.comp x ha
    have h₂ := DFunLike.congr_fun (fderiv_clm_apply hK haw) r
    change fderiv ℝ (fun z => Q z w) x r =
      κ (ξ x) (fderiv ℝ (fun z => a z w) x r) +
        fderiv ℝ (fun z => κ (ξ z)) x r (a x w) at h₂
    rw [h₁, hev w, hdK] at h₂
    exact h₂.trans (add_comm _ _)
  change extDeriv (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (Q z)) x ![u,v] = _
  rw [extDeriv_lieOneForm_eval Q x u v hQ, extDeriv_lieOneForm_eval a x u v ha,
    hd v u, hd u v, map_sub]
  abel

variable {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem gaugeParameterScalarForm_exteriorDerivative_eval
    (ψ : SmoothAction D G E M) (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (a : differenceForms ψ) (p : M) (u v : E) :
    let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p
    (Form.exteriorDerivative (gaugeParameterScalarForm κ ξ a.1)) p ![u,v] =
      (κ (dξ u) (a.1 p v) - κ (dξ v) (a.1 p u)) +
        κ (ξ p) (exteriorDerivative a.1 p ![u,v]) := by
  let e := chartAt E p
  let x := e p
  let i : E → M := e.symm
  let A := a.1.inChart p
  let X : E → D := ξ ∘ i
  let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) i x
  have hp : p ∈ e.source := mem_chart_source E p
  have hx : x ∈ e.target := e.map_source hp
  have hN := e.open_target.mem_nhds hx
  have hi₀ : i x = p := e.left_inv hp
  have hi : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) i x :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i x).mdifferentiableAt (by simp)
  have hX : DifferentiableAt ℝ X x :=
    ((hξ.mdifferentiableAt (by simp)).comp x hi).differentiableAt
  have hA : DifferentiableAt ℝ A x := ((a.2.smooth p).contDiffAt hN).differentiableAt (by simp)
  have hh := localGaugePairing_extDeriv_eval κ X A x (de u) (de v) hX hA
  have hC : di.comp de = ContinuousLinearMap.id ℝ E :=
    Ch15ChartNaturality.chartInverse_forwardDeriv p p hp
  have hCV (w : E) : di (de w) = w := DFunLike.congr_fun hC w
  have hCoeff (w : E) : A x (de w) = a.1 p w := by
    let a₀ (q : M) : E →L[ℝ] D := a.1 q
    change a₀ (i x) (di (de w)) = a₀ p w
    rw [hCV,hi₀]
  have hDiff (w : E) : fderiv ℝ X x (de w) = dξ w := by
    let d (q : M) : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ q
    have hd : fderiv ℝ X x = (d (i x)).comp di := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (hξ.mdifferentiableAt (by simp)) hi
    rw [hd, ContinuousLinearMap.comp_apply, hCV,hi₀]
  have hξ₀ : X x = ξ p := congrArg ξ hi₀
  rw [hCoeff, hCoeff, hDiff, hDiff, hξ₀] at hh
  have hargs : (fun j : Fin 2 => de (![u,v] j)) = ![de u,de v] := by
    funext j; fin_cases j <;> rfl
  let Cd := fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A z)
  let Cr := fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    ((κ (X z)).comp (A z))
  have hD : exteriorDerivative a.1 p ![u,v] = extDeriv Cd x ![de u,de v] := by
    change extDerivWithin Cd e.target x (fun i => de (![u,v] i)) = _
    rw [hargs]
    simp only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hN]
  have hR : (Form.exteriorDerivative (gaugeParameterScalarForm κ ξ a.1)) p ![u,v] =
      extDeriv Cr x ![de u,de v] := by
    change extDerivWithin (Form.inChart (gaugeParameterScalarForm κ ξ a.1) p) e.target x
      (fun i => de (![u,v] i)) = _
    have he : Form.inChart (gaugeParameterScalarForm κ ξ a.1) p = Cr := by
      funext y
      ext w
      rfl
    rw [hargs,he]
    simp only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hN]
  change (Form.exteriorDerivative (gaugeParameterScalarForm κ ξ a.1)) p ![u,v] = _
  rw [hR,hD]
  exact hh

#print axioms gaugeParameterScalarForm_exteriorDerivative_eval

theorem gaugeParameterScalarForm_horizontal_Leibniz
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (a : differenceForms ψ) (p : M) (u v : E) :
    let H := horizontalProjection ψ A.1 p
    let Δ := gaugeParameterCovariantDifferential ψ A ξ
    (Form.exteriorDerivative (gaugeParameterScalarForm κ ξ a.1)) p ![H u,H v] =
      (κ (Δ p u) (a.1 p v) - κ (Δ p v) (a.1 p u)) +
        κ (ξ p) (exteriorDerivative a.1 p ![H u,H v]) := by
  let H := horizontalProjection ψ A.1 p
  let Δ := gaugeParameterCovariantDifferential ψ A ξ
  let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p
  let ap : E →L[ℝ] D := a.1 p
  have ha (w : E) : ap (H w) = ap w := by
    rw [horizontalProjection_apply, map_sub]
    have hz : ap (ψ.fundamental (A.1 p w) p) = 0 := a.2.horizontal _ p
    rw [hz,sub_zero]
  have hΔ (w : E) : Δ p w = dξ (H w) :=
    gaugeParameterCovariantDifferential_eq_horizontal ψ A ξ hξ hAd p w
  have hh := gaugeParameterScalarForm_exteriorDerivative_eval ψ κ ξ hξ a p (H u) (H v)
  change _ = (κ (dξ (H u)) (ap (H v)) - κ (dξ (H v)) (ap (H u))) +
    κ (ξ p) (exteriorDerivative a.1 p ![H u,H v]) at hh
  rw [ha, ha, ← hΔ, ← hΔ] at hh
  exact hh

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The degree-two form obtained by differentiating the descended
scalar pairing has genuine pullback equal to its exterior derivative upstairs. -/
theorem gaugeParameterScalarForm_descent_exteriorDerivative_pullback
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D) (a : differenceForms ψ)
    (β : Form F B 1) (hβ : β.IsSmooth)
    (hdesc : Form.pullback (E := E) π β = gaugeParameterScalarForm κ ξ a.1) :
    Form.pullback (E := E) π (Form.exteriorDerivative β) =
      Form.exteriorDerivative (gaugeParameterScalarForm κ ξ a.1) := by
  funext p
  rw [← hdesc]
  exact (Ch02Cotangent.exteriorDerivative_pullback_real π hπ.projection_smooth β hβ p).symm

#print axioms gaugeParameterScalarForm_horizontal_Leibniz
#print axioms gaugeParameterScalarForm_descent_exteriorDerivative_pullback
end CannasHarness.Smooth.Ch25Curvature

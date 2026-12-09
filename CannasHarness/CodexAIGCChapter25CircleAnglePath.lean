import CannasHarness.CodexAIGCChapter25CircleAngleShift

/-! §25.5, PDF168:b013–015: a genuine smooth circle-gauge
one-parameter family realizes the signed infinitesimal connection shift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch27CP1Moment

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)

variable {E M F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

def circleRadianGaugePath
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (t : ℝ) :
    GaugeTransformations ψ π :=
  circleAngleGauge ψ π hπ (fun x => t * θ x) (contMDiff_const.mul hθ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_apply
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (t : ℝ) (p : M) :
    (circleRadianGaugePath ψ π hπ θ hθ t).1 p =
      ψ.action (Circle.exp (t * θ (π p))) p := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_zero
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) :
    circleRadianGaugePath ψ π hπ θ hθ 0 = 1 := by
  apply Subtype.ext
  apply Diffeomorph.ext
  intro p
  rw [circleRadianGaugePath_apply,zero_mul,Circle.exp_zero,ψ.one]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_add
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (s t : ℝ) :
    circleRadianGaugePath ψ π hπ θ hθ (s+t) =
      circleRadianGaugePath ψ π hπ θ hθ s * circleRadianGaugePath ψ π hπ θ hθ t := by
  let g := circleRadianGaugePath ψ π hπ θ hθ
  apply Subtype.ext
  apply Diffeomorph.ext
  intro p
  change (g (s+t)).1 p = (g s).1 ((g t).1 p)
  have hp : π ((g t).1 p) = π p := (g t).2.2 p
  have h₁ : (g s).1 ((g t).1 p) =
      ψ.action (Circle.exp (s * θ (π ((g t).1 p)))) ((g t).1 p) :=
    circleRadianGaugePath_apply ψ π hπ θ hθ s _
  rw [h₁,hp]
  change (g (s+t)).1 p = ψ.action (Circle.exp (s * θ (π p))) ((g t).1 p)
  rw [show (g t).1 p = ψ.action (Circle.exp (t * θ (π p))) p from rfl,
    ← ψ.mul, ← Circle.exp_add]
  change ψ.action (Circle.exp ((s+t) * θ (π p))) p =
    ψ.action (Circle.exp (s * θ (π p) + t * θ (π p))) p
  rw [add_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_inverse_apply
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (t : ℝ) (p : M) :
    (circleRadianGaugePath ψ π hπ θ hθ t).1.symm p =
      ψ.action (Circle.exp (-(t * θ (π p)))) p :=
  circleAngleGauge_inverse_apply ψ π hπ _ _ p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_inverse_jointlySmooth
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) :
    ContMDiff ((R).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (circleRadianGaugePath ψ π hπ θ hθ tx.1).1.symm tx.2) := by
  have h : ContMDiff ((R).prod 𝓘(ℝ,E)) R ∞
      (fun tx : ℝ × M => -(tx.1 * θ (π tx.2))) :=
    (contMDiff_fst.mul (hθ.comp (hπ.projection_smooth.comp contMDiff_snd))).neg
  have hc := ψ.smooth.comp ((contMDiff_circleExp.comp h).prodMk contMDiff_snd)
  have he : (fun tx : ℝ × M => (circleRadianGaugePath ψ π hπ θ hθ tx.1).1.symm tx.2) =
      (fun tx : ℝ × M => ψ.action (Circle.exp (-(tx.1 * θ (π tx.2)))) tx.2) :=
    funext (fun tx => circleRadianGaugePath_inverse_apply ψ π hπ θ hθ tx.1 tx.2)
  rw [he]
  exact hc

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_inverse_velocity
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (p : M) :
    (show ℝ →L[ℝ] E from mfderiv R 𝓘(ℝ,E)
      (fun t => (circleRadianGaugePath ψ π hπ θ hθ t).1.symm p) 0) 1 =
      -(show E from ψ.fundamental (θ (π p) • cp1CircleGenerator) p) := by
  let k : ℝ →L[ℝ] ℝ := (-(θ (π p))) • ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → M := fun t => ψ.action (Circle.exp t) p
  let L : ℝ →L[ℝ] E := mfderiv R 𝓘(ℝ,E) f 0
  have hf : ContMDiff R 𝓘(ℝ,E) ∞ f :=
    (orbit_map_contMDiff ψ p).comp contMDiff_circleExp
  have he : (fun t => (circleRadianGaugePath ψ π hπ θ hθ t).1.symm p) = f ∘ k := by
    funext t
    rw [circleRadianGaugePath_inverse_apply]
    change ψ.action (Circle.exp (-(t * θ (π p)))) p =
      ψ.action (Circle.exp (-(θ (π p)) * t)) p
    rw [mul_comm t (θ (π p)),neg_mul]
  have hd : (show ℝ →L[ℝ] E from mfderiv R 𝓘(ℝ,E) (f ∘ k) 0) = L.comp k := by
    have hk : k 0 = 0 := k.map_zero
    have h : (show ℝ →L[ℝ] E from mfderiv R 𝓘(ℝ,E) (f ∘ k) 0) =
        (show ℝ →L[ℝ] E from mfderiv R 𝓘(ℝ,E) f (k 0)).comp k := by
      rw [mfderiv_comp 0 (hf.mdifferentiableAt (by simp)) k.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv,k.fderiv]
      rfl
    rw [hk] at h
    exact h
  rw [he,hd,ContinuousLinearMap.comp_apply]
  have hK : k 1 = -(θ (π p)) := by
    change -(θ (π p)) * 1 = _
    rw [mul_one]
  rw [hK, map_neg]
  let O : Circle → M := fun g => ψ.action g p
  let dO (g : Circle) : C →L[ℝ] E := mfderiv J 𝓘(ℝ,E) O g
  let dExp : ℝ →L[ℝ] C := mfderiv R J Circle.exp 0
  have hL : L = (dO (Circle.exp 0)).comp dExp :=
    mfderiv_comp 0 ((orbit_map_contMDiff ψ p).mdifferentiableAt (by simp))
      ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
  rw [Circle.exp_zero] at hL
  rw [hL,ContinuousLinearMap.comp_apply]
  have hExp : dExp (θ (π p)) = θ (π p) • cp1CircleGenerator := by
    have hz : dExp ((θ (π p)) • (1 : ℝ)) = θ (π p) • dExp 1 := map_smul dExp _ _
    rw [smul_eq_mul,mul_one] at hz
    exact hz
  rw [hExp]
  rfl

#print axioms circleRadianGaugePath_zero
#print axioms circleRadianGaugePath_add
#print axioms circleRadianGaugePath_inverse_jointlySmooth
#print axioms circleRadianGaugePath_inverse_velocity

theorem circleRadianGaugePath_connection_hasDerivAt
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    HasDerivAt (fun t : ℝ => ((circleRadianGaugePath ψ π hπ θ hθ t • A).1 p) v)
      (-(dθ (dπ v) • cp1CircleGenerator)) 0 := by
  let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
  let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
  let L : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight cp1CircleGenerator
  let ξ : M → C := L ∘ θ ∘ π
  have hξ : ContMDiff 𝓘(ℝ,E) J ∞ ξ :=
    L.contDiff.contMDiff.comp (hθ.comp hπ.projection_smooth)
  let g := circleRadianGaugePath ψ π hπ θ hθ
  have h0 (q : M) : (g 0).1.symm q = q := by
    rw [circleRadianGaugePath_inverse_apply,zero_mul,neg_zero,Circle.exp_zero,ψ.one]
  have h := gaugeInverse_pullback_hasDerivAt_zero ψ π g
    (circleRadianGaugePath_inverse_jointlySmooth ψ π hπ θ hθ) h0 A ξ hξ
    (circleRadianGaugePath_inverse_velocity ψ π hπ θ hθ) p v
  have hξD : (show E →L[ℝ] C from mfderiv 𝓘(ℝ,E) J ξ p) = L.comp (dθ.comp dπ) := by
    unfold ξ
    rw [mfderiv_comp p L.differentiableAt.mdifferentiableAt
      ((hθ.comp hπ.projection_smooth).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv,
      mfderiv_comp p (hθ.mdifferentiableAt (by simp)) (hπ.projection_smooth.mdifferentiableAt (by simp))]
    rfl
  have hs : gaugeParameterCovariantDifferential ψ A ξ p v = dθ (dπ v) • cp1CircleGenerator := by
    let dξ : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J ξ p
    change dξ v - connectionAdjointDifferential (G := Circle) (A.1 p v) (ξ p) = _
    have hd : dξ = L.comp (dθ.comp dπ) := hξD
    rw [hd, connectionAdjointDifferential_eq_lieBracketAtUnit,
      lieBracketAtUnit_eq_zero_of_comm, sub_zero]
    rfl
  rw [hs] at h
  exact h

theorem circleRadianGaugePath_scalar_connection_hasDerivAt
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    HasDerivAt (fun t : ℝ => unitAngularCovector (((circleRadianGaugePath ψ π hπ θ hθ t • A).1 p) v))
      (-dθ (dπ v)) 0 := by
  intro dθ dπ
  have h := unitAngularCovector.hasFDerivAt.comp_hasDerivAt 0
    (circleRadianGaugePath_connection_hasDerivAt ψ π hπ θ hθ A p v)
  change HasDerivAt _ (unitAngularCovector (-(dθ (dπ v) • cp1CircleGenerator))) 0 at h
  rw [map_neg,map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one] at h
  exact h

#print axioms circleRadianGaugePath_connection_hasDerivAt
#print axioms circleRadianGaugePath_scalar_connection_hasDerivAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleRadianGaugePath_jointlySmooth
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) :
    ContMDiff ((R).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (circleRadianGaugePath ψ π hπ θ hθ tx.1).1 tx.2) := by
  have h : ContMDiff ((R).prod 𝓘(ℝ,E)) R ∞ (fun tx : ℝ × M => tx.1 * θ (π tx.2)) :=
    contMDiff_fst.mul (hθ.comp (hπ.projection_smooth.comp contMDiff_snd))
  exact ψ.smooth.comp ((contMDiff_circleExp.comp h).prodMk contMDiff_snd)

#print axioms circleRadianGaugePath_jointlySmooth
end CannasHarness.Smooth.Ch25Curvature

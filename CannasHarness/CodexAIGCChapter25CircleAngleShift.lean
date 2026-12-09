import CannasHarness.CodexAIGCChapter25CircleNativeCurvature
import CannasHarness.CodexAIGCUnnumbered25GaugeMappingGroup
import CannasHarness.CodexAIGCUnnumbered27CP1DualMoment

/-! §25.5, PDF168:b011–012: the signed finite gauge shift for a
specified smooth real angle, in radians for the literal circle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch27CP1Moment

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)

variable {E M F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem circleAngularOrbit_derivative
    (ψ : SmoothAction C Circle E M) (p : M) (t : ℝ) :
    mfderiv R 𝓘(ℝ,E) (fun a : ℝ => ψ.action (Circle.exp a) p) 0 t =
      ψ.fundamental (t • cp1CircleGenerator) p := by
  let orb : Circle → M := fun g => ψ.action g p
  let dExp : ℝ →L[ℝ] C := mfderiv R J Circle.exp 0
  let dOrb (g : Circle) : C →L[ℝ] E := mfderiv J 𝓘(ℝ,E) orb g
  have hd := mfderiv_comp (0 : ℝ)
    ((orbit_map_contMDiff ψ p).mdifferentiableAt (by simp))
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
  have he : dExp t = t • cp1CircleGenerator := by
    have hh : dExp (t • (1 : ℝ)) = t • dExp 1 := map_smul dExp t 1
    rw [smul_eq_mul,mul_one] at hh
    exact hh
  let dAct : ℝ →L[ℝ] E :=
    mfderiv R 𝓘(ℝ,E) (fun a : ℝ => ψ.action (Circle.exp a) p) 0
  have h : dAct = (dOrb (Circle.exp 0)).comp dExp := hd
  rw [Circle.exp_zero] at h
  change dAct t = dOrb 1 (t • cp1CircleGenerator)
  rw [h,ContinuousLinearMap.comp_apply,he]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleAngleActor_connection_eval
    (ψ : SmoothAction C Circle E M) (A : ConnectionForms ψ)
    (s : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) R ∞ s) (p : M) (v : E) :
    let f := fun q => ψ.action (Circle.exp (s q)) q
    let Df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
    let ds : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) R s p
    A.1 (f p) (Df v) = A.1 p v + ds v • cp1CircleGenerator := by
  let g := Circle.exp (s p)
  let τ : M → ℝ := fun q => s q - s p
  let H : ℝ × M → M := fun z => ψ.action (Circle.exp z.1) z.2
  let j : M → ℝ × M := fun q => (τ q,q)
  let k := H ∘ j
  let f : M → M := fun q => ψ.action (Circle.exp (s q)) q
  have hτ : ContMDiff 𝓘(ℝ,E) R ∞ τ := hs.sub contMDiff_const
  have hH : ContMDiff ((R).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ H :=
    ψ.smooth.comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)
  have hj : ContMDiff 𝓘(ℝ,E) ((R).prod 𝓘(ℝ,E)) ∞ j := hτ.prodMk contMDiff_id
  have hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k := hH.comp hj
  have h0 : j p = (0,p) := by simp [j,τ]
  have hp : k p = p := by
    change ψ.action (Circle.exp (τ p)) p = p
    rw [show τ p = 0 by simp [τ],Circle.exp_zero,ψ.one]
  have heq : f = ψ.action g ∘ k := by
    funext q
    change ψ.action (Circle.exp (s q)) q = ψ.action g (ψ.action (Circle.exp (τ q)) q)
    rw [← ψ.mul,← Circle.exp_add]
    congr 2
    simp [τ]
  let ds : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) R s p
  let dτ : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) R τ p
  let dj : E →L[ℝ] ℝ × E := mfderiv 𝓘(ℝ,E) ((R).prod 𝓘(ℝ,E)) j p
  let dk : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k p
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p
  let dg (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) q
  let dH (z : ℝ × M) : ℝ × E →L[ℝ] E := mfderiv ((R).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) H z
  have hDτ : dτ = ds := by
    change (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) R (s - fun _ => s p) p) = ds
    rw [mfderiv_sub (hs.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
    change ds - (0 : E →L[ℝ] ℝ) = ds
    exact sub_zero ds
  have hDj : dj v = (ds v,v) := by
    let dId : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : M → M) p
    have hI : dId = ContinuousLinearMap.id ℝ E := mfderiv_id
    have hd : dj = dτ.prod dId :=
      mfderiv_prodMk (hτ.mdifferentiableAt (by simp)) mdifferentiableAt_id
    rw [hd,hDτ,hI]
    rfl
  have hDk : dk = (dH (j p)).comp dj :=
    mfderiv_comp p (hH.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hDf : df = (dg p).comp dk := by
    have h₁ : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g ∘ k) p) =
        (dg (k p)).comp dk :=
      mfderiv_comp p ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
        (hk.mdifferentiableAt (by simp))
    rw [← heq,hp] at h₁
    exact h₁
  have hDr : dH (0,p) (ds v,v) = (show E from ψ.fundamental ((ds v) • cp1CircleGenerator) p) + v := by
    let d₁ : ℝ →L[ℝ] E := mfderiv R 𝓘(ℝ,E) (fun t : ℝ => H (t,p)) 0
    let d₂ : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => H (0,q)) p
    have hx : dH (0,p) (ds v,v) = d₁ (ds v) + d₂ v :=
      mfderiv_prod_eq_add_apply (hH.mdifferentiableAt (by simp))
    have h₂ : (fun q : M => H (0,q)) = id := by
      funext q
      change ψ.action (Circle.exp 0) q = q
      rw [Circle.exp_zero,ψ.one]
    have he : d₂ = ContinuousLinearMap.id ℝ E := by
      change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => H (0,q)) p) = _
      rw [h₂,mfderiv_id]
      rfl
    rw [hx,he,ContinuousLinearMap.id_apply]
    exact congrArg (fun w : E => w + v) (circleAngularOrbit_derivative ψ p (ds v))
  have hK : dk v = (show E from ψ.fundamental ((ds v) • cp1CircleGenerator) p) + v := by
    rw [hDk,ContinuousLinearMap.comp_apply,hDj,h0,hDr]
  have hfp : f p = ψ.action g p := rfl
  change A.1 (f p) (df v) = _
  rw [hfp,hDf,ContinuousLinearMap.comp_apply]
  have hA : A.1 (ψ.action g p) (dg p (dk v)) = A.1 p (dk v) := by
    have hh := A.2.equivariant g p (dk v)
    change _ = adjointCLM (D := C) g (A.1 p (dk v)) at hh
    rw [connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply] at hh
    exact hh
  rw [hA,hK]
  let ap : E →L[ℝ] C := A.1 p
  let u : E := ψ.fundamental ((ds v) • cp1CircleGenerator) p
  change ap (u + v) = ap v + ds v • cp1CircleGenerator
  rw [map_add, show ap u = ds v • cp1CircleGenerator from A.2.vertical _ p, add_comm]

#print axioms circleAngleActor_connection_eval

section Principal
variable [FiniteDimensional ℝ E]

def circleAngleGauge (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) :
    GaugeTransformations ψ π :=
  gaugeFromSmoothMap hπ ⟨Circle.exp ∘ θ, contMDiff_circleExp.comp hθ⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem circleAngleGauge_inverse_apply
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ) (p : M) :
    (circleAngleGauge ψ π hπ θ hθ).1.symm p =
      ψ.action (Circle.exp (-(θ (π p)))) p := by
  change ψ.action ((Circle.exp (θ (π p)))⁻¹) p = _
  rw [Circle.exp_neg]

omit [FiniteDimensional ℝ E] in
/-- Finite exact gauge shift on the genuine connection under a given
real radian angle; no existence of a global lift for arbitrary gauges. -/
theorem circleAngleGauge_connection_shift
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    ((circleAngleGauge ψ π hπ θ hθ • A).1 p) v =
      A.1 p v - dθ (dπ v) • cp1CircleGenerator := by
  let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
  let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
  let s := -(θ ∘ π)
  let f := fun q : M => ψ.action (Circle.exp (s q)) q
  have hs : ContMDiff 𝓘(ℝ,E) R ∞ s := (hθ.comp hπ.projection_smooth).neg
  let g := circleAngleGauge ψ π hπ θ hθ
  have hEq : (g.1.symm : M → M) = f :=
    funext (circleAngleGauge_inverse_apply ψ π hπ θ hθ)
  change pullback g.1.symm A.1 p v = A.1 p v - dθ (dπ v) • cp1CircleGenerator
  let d (k : M → M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k p
  change A.1 (g.1.symm p) (d g.1.symm v) = _
  rw [hEq]
  have hh := circleAngleActor_connection_eval ψ A s hs p v
  let ds : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) R s p
  change A.1 (f p) (d f v) = A.1 p v + ds v • cp1CircleGenerator at hh
  have hc : ds = -(dθ.comp dπ) := by
    unfold ds s
    rw [mfderiv_neg, mfderiv_comp p (hθ.mdifferentiableAt (by simp))
      (hπ.projection_smooth.mdifferentiableAt (by simp))]
    rfl
  rw [hh,hc,neg_apply,ContinuousLinearMap.comp_apply,neg_smul,sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
theorem circleAngleGauge_scalar_connection_shift
    (ψ : SmoothAction C Circle E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,F) R ∞ θ)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let dθ : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) R θ (π p)
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    unitAngularCovector (((circleAngleGauge ψ π hπ θ hθ • A).1 p) v) =
      unitAngularCovector (A.1 p v) - dθ (dπ v) := by
  rw [circleAngleGauge_connection_shift, map_sub,map_smul, unitAngularCovector_apply_generator]
  simp only [smul_eq_mul,mul_one]

#print axioms circleAngleGauge_inverse_apply
#print axioms circleAngleGauge_connection_shift
#print axioms circleAngleGauge_scalar_connection_shift
end Principal
end CannasHarness.Smooth.Ch25Curvature

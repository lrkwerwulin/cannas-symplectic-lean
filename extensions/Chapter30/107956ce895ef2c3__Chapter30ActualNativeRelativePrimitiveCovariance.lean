import CannasHarness.Chapter30ActualNativeGlobalHomotopyEndpoint
import CannasHarness.Chapter30ActualCircleCurvatureHorizontal

/-! Native relative integral covariance under a genuine smooth map
commuting with the actual homotopy. Exact native mixed derivative
and continuous-linear evaluation commute with the actual integral;
invariance of the primitive is not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actualNativeHomotopyIntegrand_eval
    (H : M×ℝ→M) (η : Form E M 2) (p : M) (r : ℝ) (v : E) :
    let L : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (p,r)
    actualNativeHomotopyIntegrand H η p r ![v]=Form.eval₂ η (H (p,r)) (L (0,1)) (L (v,0)) := by
  let L : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (p,r)
  let Ω : E [⋀^Fin 2]→L[ℝ] ℝ := η (H (p,r))
  change ((Ω.curryLeft (L (0,1))).compContinuousLinearMap
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ))) ![v]=Ω ![L (0,1),L (v,0)]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Differentiate the actual commuting square in both time and
spatial directions, not merely each integral coefficient. -/
theorem actual_native_homotopy_commuting_derivative
    (H : M×ℝ→M) (hH : ContMDiff IP IE ∞ H) (a : M→M) (ha : ContMDiff IE IE ∞ a)
    (hEq : ∀ p r,H (a p,r)=a (H (p,r))) (p : M) (r : ℝ) (u : E×ℝ) :
    let T : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (p,r)
    let U : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (a p,r)
    let A : E→L[ℝ] E := mfderiv IE IE a p
    let B : E→L[ℝ] E := mfderiv IE IE a (H (p,r))
    U (A u.1,u.2)=B (T u) := by
  let K : M×ℝ→M×ℝ := fun q => (a q.1,q.2)
  let q := (p,r)
  have hK : ContMDiff IP IP ∞ K := (ha.comp contMDiff_fst).prodMk contMDiff_snd
  have hF : H ∘ K=a ∘ H := funext fun q => hEq q.1 q.2
  let T : (E×ℝ)→L[ℝ] E := mfderiv IP IE H q
  let U : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (K q)
  let A : E→L[ℝ] E := mfderiv IE IE a p
  let B : E→L[ℝ] E := mfderiv IE IE a (H q)
  let J : (E×ℝ)→L[ℝ] (E×ℝ) := mfderiv IP IP K q
  let F : (E×ℝ)→L[ℝ] E := mfderiv IP IE (a ∘ Prod.fst) q
  let S : (E×ℝ)→L[ℝ] ℝ := mfderiv IP IR (Prod.snd : M×ℝ→ℝ) q
  let P : (E×ℝ)→L[ℝ] E := mfderiv IP IE (Prod.fst : M×ℝ→M) q
  have hJ : J=F.prod S := mfderiv_prodMk
    ((ha.comp contMDiff_fst).mdifferentiableAt (by simp)) mdifferentiableAt_snd
  have hF' : F=A.comp P := mfderiv_comp q (ha.mdifferentiableAt (by simp)) mdifferentiableAt_fst
  have hP : P=ContinuousLinearMap.fst ℝ E ℝ := mfderiv_fst
  have hS : S=ContinuousLinearMap.snd ℝ E ℝ := mfderiv_snd
  have hJu : J u=(A u.1,u.2) := by rw [hJ,hF',hP,hS]; rfl
  have hg := mfderiv_comp_apply q (hH.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp)) u
  rw [hF] at hg
  have hh := mfderiv_comp_apply q (ha.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp)) u
  have h := hg.symm.trans hh
  change U (J u)=B (T u) at h
  rw [hJu] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- The actual radial primitive inherits invariance for every given
genuine smooth action element that commutes with the homotopy and
preserves the original closed form. No averaging or supplied
primitive invariance is used. -/
theorem actual_native_global_homotopy_primitive_covariant
    (H : M×ℝ→M) (hH : ContMDiff IP IE ∞ H)
    (η : Form E M 2) (hη : η.IsSmooth)
    (a : M→M) (ha : ContMDiff IE IE ∞ a)
    (hEq : ∀ p r,H (a p,r)=a (H (p,r))) (hInv : Form.pullback a η=η) :
    Form.pullback a (actualNativeGlobalHomotopyPrimitive H η)=
      actualNativeGlobalHomotopyPrimitive H η := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro z
  let v : E := z 0
  have hz : z=![v] := by funext j; fin_cases j; rfl
  rw [hz]
  change Form.eval₁ (Form.pullback a (actualNativeGlobalHomotopyPrimitive H η) : Form E M 1) p v=
    Form.eval₁ (actualNativeGlobalHomotopyPrimitive H η) p v
  rw [actual_native_form_eval₁_pullback]
  let A : E→L[ℝ] E := mfderiv IE IE a p
  let E₁ := ContinuousAlternatingMap.apply ℝ E ℝ ![A v]
  let E₀ := ContinuousAlternatingMap.apply ℝ E ℝ ![v]
  have hI (x : M) : IntervalIntegrable (actualNativeHomotopyIntegrand H η x) volume 0 1 :=
    (actual_native_homotopy_integrand_time_continuous H η hH hη x).intervalIntegrable 0 1
  change E₁ (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H η (a p) r)=
    E₀ (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H η p r)
  rw [← E₁.intervalIntegral_comp_comm (hI (a p)),← E₀.intervalIntegral_comp_comm (hI p)]
  apply intervalIntegral.integral_congr
  intro r _hr
  change actualNativeHomotopyIntegrand H η (a p) r ![A v]=actualNativeHomotopyIntegrand H η p r ![v]
  rw [actualNativeHomotopyIntegrand_eval,actualNativeHomotopyIntegrand_eval]
  let T : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (p,r)
  let U : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (a p,r)
  let B : E→L[ℝ] E := mfderiv IE IE a (H (p,r))
  change Form.eval₂ η (H (a p,r)) (U (0,1)) (U (A v,0))=
    Form.eval₂ η (H (p,r)) (T (0,1)) (T (v,0))
  have h₀ := actual_native_homotopy_commuting_derivative H hH a ha hEq p r (0,1)
  change U (A 0,1)=B (T (0,1)) at h₀
  rw [map_zero] at h₀
  have h₁ : U (A v,0)=B (T (v,0)) :=
    actual_native_homotopy_commuting_derivative H hH a ha hEq p r (v,0)
  rw [h₀,h₁,hEq]
  have h := congrArg (fun C : Form E M 2 => Form.eval₂ C (H (p,r)) (T (0,1)) (T (v,0))) hInv
  rw [actual_native_form_eval₂_pullback] at h
  exact h

#print axioms actual_native_homotopy_commuting_derivative
#print axioms actual_native_global_homotopy_primitive_covariant
end CannasHarness.Smooth.Ch30ActualCircleCoupling

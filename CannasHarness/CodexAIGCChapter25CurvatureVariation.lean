import CannasHarness.CodexAIGCChapter25GaugeIntegralInvariance
import CannasHarness.CodexAIGCChapter25FormDecomposition

/-! Cannas §25.4 PDF167:b002–004: directional variation of the actual
curvature on the actual affine line of principal connections. This
does not assert an infinitesimal gauge moment-map identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem exteriorDerivative_connection_add_smul
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ) (s : ℝ) (p : M) :
    exteriorDerivative (A.val + s • a.val) p =
      exteriorDerivative A.val p + s • exteriorDerivative a.val p := by
  let e := chartAt E p
  let y := e p
  let U := e.target
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := D) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let C₁ : E → E [⋀^Fin 1]→L[ℝ] D := T ∘ A.val.inChart p
  let C₂ : E → E [⋀^Fin 1]→L[ℝ] D := T ∘ a.val.inChart p
  let C : E → E [⋀^Fin 1]→L[ℝ] D := T ∘ (A.val + s • a.val).inChart p
  have hy : y ∈ U := e.map_source (mem_chart_source E p)
  have hu : UniqueDiffWithinAt ℝ U y := e.open_target.uniqueDiffOn y hy
  have h1 : DifferentiableWithinAt ℝ C₁ U y :=
    ((T.contDiff.comp_contDiffOn (A.property.smooth p)) y hy).differentiableWithinAt (by simp)
  have h2 : DifferentiableWithinAt ℝ C₂ U y :=
    ((T.contDiff.comp_contDiffOn (a.property.smooth p)) y hy).differentiableWithinAt (by simp)
  have hC : C = C₁ + s • C₂ := by
    funext t
    change T ((A.val + s • a.val).inChart p t) = T (A.val.inChart p t) + s • T (a.val.inChart p t)
    rw [inChart_add, inChart_smul]
    change T (A.val.inChart p t + s • a.val.inChart p t) = _
    rw [map_add, map_smul]
  let L : (E [⋀^Fin 2]→L[ℝ] D) →L[ℝ] E [⋀^Fin 2]→L[ℝ] D :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM de
  change L (extDerivWithin C U y) = L (extDerivWithin C₁ U y) + s • L (extDerivWithin C₂ U y)
  rw [hC, extDerivWithin_add hu h1 (h2.const_smul s), extDerivWithin_smul _ _ hu,
    map_add, map_smul]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem alternating_two_eval_add_smul
    (T : E [⋀^Fin 2]→L[ℝ] D) (u v a b : E) (t : ℝ) :
    T ![u+t • a,v+t • b] = T ![u,v] + t • (T ![a,v]+T ![u,b]) + (t*t) • T ![a,b] := by
  have addOne (u a v : E) : T ![u+a,v] = T ![u,v] + T ![a,v] := by
    rw [show (![u+a,v] : Fin 2 → E) = update ![u,v] 0 (u+a) by ext i; fin_cases i <;> simp,
      T.map_update_add]
    congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> simp
  have addTwo (u v b : E) : T ![u,v+b] = T ![u,v] + T ![u,b] := by
    rw [show (![u,v+b] : Fin 2 → E) = update ![u,v] 1 (v+b) by ext i; fin_cases i <;> simp,
      T.map_update_add]
    congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> simp
  have smulOne (a v : E) : T ![t • a,v] = t • T ![a,v] := by
    rw [show (![t • a,v] : Fin 2 → E) = update ![a,v] 0 (t • a) by ext i; fin_cases i <;> simp,
      T.map_update_smul]
    congr 1; congr 1; ext i; fin_cases i <;> simp
  have smulTwo (u b : E) : T ![u,t • b] = t • T ![u,b] := by
    rw [show (![u,t • b] : Fin 2 → E) = update ![u,b] 1 (t • b) by ext i; fin_cases i <;> simp,
      T.map_update_smul]
    congr 1; congr 1; ext i; fin_cases i <;> simp
  rw [addOne, addTwo, addTwo, smulOne, smulTwo, smulOne, smulTwo, smul_smul, smul_add]
  abel

/-- The bona fide line of principal connection forms. -/
def curvatureConnectionLine (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (t : ℝ) : ConnectionForms ψ :=
  ⟨A.val + t • a.val, connection_add ψ A.property (t • a).property⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- At the beginning of the genuine affine line, the first curvature
variation is the exterior derivative of the variation on the horizontal
arguments, plus the two terms from varying horizontal projection. -/
theorem curvature_affineLine_hasDerivAt_zero
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (p : M) (u v : E) :
    let H := horizontalProjection ψ A.val p
    let N := -((fundamentalCLM ψ p).comp (show E →L[ℝ] D from a.val p))
    HasDerivAt (fun t : ℝ => curvature ψ (curvatureConnectionLine ψ A a t).val p ![u,v])
      (exteriorDerivative a.val p ![H u,H v] +
        exteriorDerivative A.val p ![N u,H v] + exteriorDerivative A.val p ![H u,N v]) 0 := by
  let H := horizontalProjection ψ A.val p
  let N := -((fundamentalCLM ψ p).comp (show E →L[ℝ] D from a.val p))
  let B := exteriorDerivative A.val p
  let C := exteriorDerivative a.val p
  let P₀ := B ![H u,H v]
  let P₁ := C ![H u,H v] + B ![N u,H v] + B ![H u,N v]
  let P₂ := B ![N u,N v] + C ![N u,H v] + C ![H u,N v]
  let P₃ := C ![N u,N v]
  have hp (t : ℝ) (x : E) : horizontalProjection ψ (A.val + t • a.val) p x = H x + t • N x := by
    let e : E →L[ℝ] D := A.val p
    let f : E →L[ℝ] D := a.val p
    let L := fundamentalCLM ψ p
    change x - L (e x + t • f x) = (x - L (e x)) + t • (-L (f x))
    rw [map_add, map_smul, smul_neg]
    abel
  have hpoly : (fun t : ℝ => curvature ψ (A.val + t • a.val) p ![u,v]) =
      fun t => P₀ + t • P₁ + (t*t) • P₂ + (t*t*t) • P₃ := by
    funext t
    let Ht := horizontalProjection ψ (A.val + t • a.val) p
    have hvec : (fun i : Fin 2 => Ht (![u,v] i)) = ![H u + t • N u,H v + t • N v] := by
      funext i
      fin_cases i
      · exact hp t u
      · exact hp t v
    change (exteriorDerivative (A.val + t • a.val) p) (fun i => Ht (![u,v] i)) = _
    rw [hvec, exteriorDerivative_connection_add_smul ψ A a t p]
    change B ![H u + t • N u,H v + t • N v] + t • C ![H u + t • N u,H v + t • N v] = _
    rw [alternating_two_eval_add_smul, alternating_two_eval_add_smul]
    simp only [P₀,P₁,P₂,P₃,smul_add,smul_smul]
    have hmul : t * (t*t) = t*t*t := by ring
    rw [hmul]
    abel
  change HasDerivAt (fun t : ℝ => curvature ψ (A.val + t • a.val) p ![u,v]) P₁ 0
  rw [hpoly]
  have ht := hasDerivAt_id (0 : ℝ)
  have hsq := ht.mul ht
  have hcu := hsq.mul ht
  have h₁ := ht.smul_const P₁
  have h₂ := hsq.smul_const P₂
  have h₃ := hcu.smul_const P₃
  have hh := ((h₁.const_add P₀).add h₂).add h₃
  convert hh using 1
  · funext t
    rfl
  · simp [Pi.mul_apply]

#print axioms curvature_affineLine_hasDerivAt_zero
end CannasHarness.Smooth.Ch25Curvature

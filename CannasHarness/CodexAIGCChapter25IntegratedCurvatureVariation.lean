import CannasHarness.CodexAIGCChapter25SmoothCurvatureVariation

/-! Cannas §25.4 PDF167:b002–004: differentiation of the actual oriented curvature integral by exact polynomial interpolation. -/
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


omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem curvatureCurve_eval_polynomial (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (p : M) (w : Fin 2 → E) :
    ∃ P₀ P₁ P₂ P₃ : D, ∀ t : ℝ,
      curvatureMap ψ (curvatureConnectionLine ψ A a t) p w =
        P₀ + t • P₁ + (t*t) • P₂ + (t*t*t) • P₃ := by
  have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  let u := w 0
  let v := w 1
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

  exact ⟨P₀,P₁,P₂,P₃,fun t => congrFun hpoly t⟩
open Ch25InvariantWedge Ch25BasicDescent
  Ch17TopFormLinearity Ch17CompactTopIntegral Ch17EuclideanStokes

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

theorem pairedCurvature_descends_native
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hEq : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    ∃! β : Form F B 2, β.IsSmooth ∧
      Form.pullback (E := E) π β = pairedLieTwoForm κ ξ (curvatureMap ψ A) := by
  let C := smoothCurvatureMap ψ π hπ A
  apply basicTwoForm_exists_smoothDescended hπ
  refine ⟨pairedLieTwoForm_isSmooth κ ξ hξ _ C.property.2, ?_, ?_⟩
  · intro p u v hu
    change κ (ξ p) (C.val p ![u,v]) = 0
    rw [C.property.1.1 p ![u,v] 0 hu, map_zero]
  · intro g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    change κ (ξ (ψ.action g p)) (C.val (ψ.action g p) (fun i => dg (v i))) =
      κ (ξ p) (C.val p v)
    have h := DFunLike.congr_fun (C.property.1.2 g p) v
    change C.val (ψ.action g p) (fun i => dg (v i)) = adjointCLM (D := D) g (C.val p v) at h
    rw [h,hEq]
    exact hκ g _ _

/-- The genuine compact-base integrand, defined for every connection. -/
def pairedCurvatureBaseForm
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hEq : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    SmoothForms (E := F) (M := B) 2 :=
  ⟨(pairedCurvature_descends_native ψ π hπ A κ hκ ξ hξ hEq).exists.choose,
   (pairedCurvature_descends_native ψ π hπ A κ hκ ξ hξ hEq).exists.choose_spec.1⟩

/-- The native descended curvature derivative, bundled in the very same
domain of the compact linear integral. -/
def pairedCurvatureVariationBaseForm
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hEq : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    SmoothForms (E := F) (M := B) 2 :=
  ⟨(pairedCurvatureVariation_descends_native ψ π hπ A a κ hκ ξ hξ hEq).exists.choose,
   (pairedCurvatureVariation_descends_native ψ π hπ A a κ hκ ξ hξ hEq).exists.choose_spec.1⟩

private def cubicLinear {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V) : V :=
  (1/12 : ℝ) • ((8 : ℝ) • (f 1 - f (-1)) - (f 2 - f (-2)))

private def cubicQuadratic {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V) : V :=
  (1/2 : ℝ) • (f 1 + f (-1) - (2 : ℝ) • f 0)

private def cubicCubic {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V) : V :=
  (1/2 : ℝ) • (f 1 - f (-1)) - cubicLinear f

private theorem cubic_reconstruct {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Z₀ Z₁ Z₂ Z₃ : V) (t : ℝ) :
    let f := fun s : ℝ => Z₀ + s • Z₁ + (s*s) • Z₂ + (s*s*s) • Z₃
    f t = f 0 + t • cubicLinear f + (t*t) • cubicQuadratic f + (t*t*t) • cubicCubic f := by
  dsimp [cubicCubic,cubicQuadratic,cubicLinear]
  module

private def smoothPullbackEval (π : M → B) (p : M) (v : Fin 2 → E) :
    SmoothForms (E := F) (M := B) 2 →ₗ[ℝ] ℝ where
  toFun f := (Form.pullback (E := E) π f.val) p v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [T2Space B] [CompactSpace B]

/-- Differentiation here uses an exact finite polynomial, not an
interchange of derivative and an unproved analytic integral limit. -/
theorem pairedCurvatureIntegral_hasDerivAt_zero
    [MeasurableSpace F] [BorelSpace F] (μ : MeasureTheory.Measure F)
    [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (basis : Module.Basis (Fin 2) ℝ F)
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hEq : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    let I := compactTopIntegralLinear (M := B) μ basis
    HasDerivAt
      (fun t : ℝ => I (pairedCurvatureBaseForm ψ π hπ (curvatureConnectionLine ψ A a t) κ hκ ξ hξ hEq))
      (I (pairedCurvatureVariationBaseForm ψ π hπ A a κ hκ ξ hξ hEq)) 0 := by
  let I := compactTopIntegralLinear (M := B) μ basis
  let C := fun t : ℝ => pairedCurvatureBaseForm ψ π hπ (curvatureConnectionLine ψ A a t) κ hκ ξ hξ hEq
  let D₁ := pairedCurvatureVariationBaseForm ψ π hπ A a κ hκ ξ hξ hEq
  have hval (p : M) (v : Fin 2 → E) (t : ℝ) :
      smoothPullbackEval π p v (C t) = κ (ξ p) (curvatureMap ψ (curvatureConnectionLine ψ A a t) p v) := by
    have h := (pairedCurvature_descends_native ψ π hπ
      (curvatureConnectionLine ψ A a t) κ hκ ξ hξ hEq).exists.choose_spec.2
    exact congrArg (fun f : Form E M 2 => f p v) h
  have hvar (p : M) (v : Fin 2 → E) :
      smoothPullbackEval π p v D₁ = κ (ξ p) (curvatureVariationField ψ A a p v) := by
    have h := (pairedCurvatureVariation_descends_native ψ π hπ A a κ hκ ξ hξ hEq).exists.choose_spec.2
    exact congrArg (fun f : Form E M 2 => f p v) h
  have hC (t : ℝ) : C t = C 0 + t • cubicLinear C + (t*t) • cubicQuadratic C + (t*t*t) • cubicCubic C := by
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let P := smoothPullbackEval (E := E) (F := F) π p (show Fin 2 → E from v)
    change P (C t) = P (C 0 + t • cubicLinear C + (t*t) • cubicQuadratic C + (t*t*t) • cubicCubic C)
    simp only [cubicLinear,cubicQuadratic,cubicCubic,map_add,map_sub,map_smul]
    simp only [P,hval]
    obtain ⟨Z₀,Z₁,Z₂,Z₃,hZ⟩ := curvatureCurve_eval_polynomial ψ A a p (show Fin 2 → E from v)
    simp only [hZ,map_add,map_smul]
    exact cubic_reconstruct (κ (ξ p) Z₀) (κ (ξ p) Z₁) (κ (ξ p) Z₂) (κ (ξ p) Z₃) t
  have hD : cubicLinear C = D₁ := by
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let P := smoothPullbackEval (E := E) (F := F) π p (show Fin 2 → E from v)
    change P (cubicLinear C) = P D₁
    simp only [cubicLinear,map_sub,map_smul]
    simp only [P,hval,hvar]
    unfold curvatureVariationField
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, map_sub,map_smul]
  have hpoly : (fun t : ℝ => I (C t)) =
      fun t => I (C 0) + t * I D₁ + (t*t) * I (cubicQuadratic C) + (t*t*t) * I (cubicCubic C) := by
    funext t
    have hh := congrArg I (hC t)
    rw [hD, map_add,map_add,map_add,map_smul,map_smul,map_smul] at hh
    exact hh
  change HasDerivAt (fun t => I (C t)) (I D₁) 0
  rw [hpoly]
  have ht := hasDerivAt_id (0 : ℝ)
  have hsq := ht.mul ht
  have hcu := hsq.mul ht
  have hh := ((((ht.mul_const (I D₁)).const_add (I (C 0))).add
    (hsq.mul_const (I (cubicQuadratic C)))).add (hcu.mul_const (I (cubicCubic C))))
  simpa [Pi.add_def, Pi.mul_def] using hh

#print axioms pairedCurvatureIntegral_hasDerivAt_zero
#print axioms pairedCurvature_descends_native
end CannasHarness.Smooth.Ch25Curvature

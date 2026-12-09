import CannasHarness.CodexAIGCChapter25CurvatureVariationCovariance

/-! Cannas §25.4 PDF167:b002–004: the directional variation is an actual smooth horizontal
Ad-equivariant alternating field, via exact cubic interpolation. -/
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


/-- Exact derivative stencil on the actual affine curve of curvature fields.
The sample formula makes alternation and chart smoothness manifest. -/
def curvatureVariationField (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ) :
    LieValuedForm (D := D) (E := E) (M := M) 2 :=
  fun p => (1/12 : ℝ) • ((8 : ℝ) •
    (curvatureMap ψ (curvatureConnectionLine ψ A a 1) p -
     curvatureMap ψ (curvatureConnectionLine ψ A a (-1)) p) -
    (curvatureMap ψ (curvatureConnectionLine ψ A a 2) p -
     curvatureMap ψ (curvatureConnectionLine ψ A a (-2)) p))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curvatureVariationField_eval (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (p : M) (w : Fin 2 → E) :
    curvatureVariationField ψ A a p w = curvatureVariationEval ψ A a p w := by
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  let u := w 0
  let v := w 1
  change curvatureVariationField ψ A a p ![u,v] = curvatureVariationEval ψ A a p ![u,v]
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

  have hd := (curvature_affineLine_hasDerivAt_zero ψ A a p u v).deriv
  change curvatureVariationEval ψ A a p ![u,v] = P₁ at hd
  rw [hd]
  let C₀ := fun t : ℝ => curvature ψ (A.val + t • a.val) p ![u,v]
  change (1/12 : ℝ) • ((8 : ℝ) • (C₀ 1 - C₀ (-1)) - (C₀ 2 - C₀ (-2))) = P₁
  have hp' : C₀ = fun t => P₀ + t • P₁ + (t*t) • P₂ + (t*t*t) • P₃ := hpoly
  rw [hp']
  module

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem curvatureVariationField_smooth (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (p : M) :
    ContDiffOn ℝ ∞ (lieFormInChart (curvatureVariationField ψ A a) p) (chartAt E p).target := by
  let R := fun t => lieFormInChart (curvatureMap ψ (curvatureConnectionLine ψ A a t)) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞ (R t) (chartAt E p).target :=
    curvature_inChart_smooth ψ (curvatureConnectionLine ψ A a t) p
  have h := (((hs 1).sub (hs (-1))).const_smul (8 : ℝ) |>.sub ((hs 2).sub (hs (-2)))).const_smul (1/12 : ℝ)
  apply h.congr
  intro y _
  apply ContinuousAlternatingMap.ext
  intro v
  simp [lieFormInChart, curvatureVariationField, R]

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

/-- The true first variation belongs to the same smooth horizontal
Ad-equivariant codomain as curvature itself. -/
def smoothCurvatureVariation (ψ : SmoothAction D G E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ) :
    SmoothHorizontalAdEquivariantTwoForms (F := F) ψ π :=
  ⟨curvatureVariationField ψ A a, ⟨⟨
    fun p v i hv => (curvatureVariationField_eval ψ A a p v).trans
      (curvatureVariationEval_horizontal ψ π hπ A a p v i hv),
    fun g p => ContinuousAlternatingMap.ext (fun v => by
      let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
      let L := adjointCLM (D := D) g
      change curvatureVariationField ψ A a (ψ.action g p) (fun i => dg (v i)) =
        L (curvatureVariationField ψ A a p v)
      rw [curvatureVariationField_eval, curvatureVariationField_eval]
      exact curvatureVariationEval_equivariant ψ A a g p v)⟩,
    curvatureVariationField_smooth ψ A a⟩⟩

open Ch25InvariantWedge Ch25BasicDescent

/-- Actual scalar pairing of a Lie-valued two-form with a gauge coefficient. -/
def pairedLieTwoForm (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (A : LieValuedForm (D := D) (E := E) (M := M) 2) : Form E M 2 :=
  fun p => (κ (ξ p)).compContinuousAlternatingMap (A p)

omit [FiniteDimensional ℝ D] in
theorem pairedLieTwoForm_isSmooth (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (A : LieValuedForm (D := D) (E := E) (M := M) 2)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (lieFormInChart A p) (chartAt E p).target) :
    (pairedLieTwoForm κ ξ A).IsSmooth := by
  intro p
  let e := chartAt E p
  let basis := Module.finBasis ℝ E
  let J := Fin 2 → Fin (Module.finrank ℝ E)
  let V := E [⋀^Fin 2]→L[ℝ] ℝ
  let ev : V →ₗ[ℝ] (J → ℝ) :=
    {toFun := fun L u => L (fun i => basis (u i))
     map_add' := by intro A B; ext u; rfl
     map_smul' := by intro t A; ext u; rfl}
  have hi : Injective ev := by
    intro A B h
    have hh := Module.Basis.ext_multilinear (f := A.toAlternatingMap.toMultilinearMap)
      (g := B.toAlternatingMap.toMultilinearMap) (fun _ => basis) (fun u => congrFun h u)
    ext u
    exact DFunLike.congr_fun hh u
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.mpr hi)
  let Lc := L.toContinuousLinearMap
  let C : E → V := (pairedLieTwoForm κ ξ A).inChart p
  have hξc : ContDiffOn ℝ ∞ (ξ ∘ e.symm) e.target :=
    (hξ.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun y => ev (C y)) e.target := by
    apply contDiffOn_pi.2
    intro u
    let v : Fin 2 → E := fun i => basis (u i)
    let T := ContinuousAlternatingMap.apply ℝ E D v
    have h1 : ContDiffOn ℝ ∞ (fun y => T (lieFormInChart A p y)) e.target :=
      T.contDiff.comp_contDiffOn (hA p)
    exact (κ.contDiff.comp_contDiffOn hξc).clm_apply h1
  apply (Lc.contDiff.comp_contDiffOn hh).congr
  intro y _
  exact (LinearMap.congr_fun hL (C y)).symm

theorem pairedCurvatureVariation_descends_native
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ B]
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hEq : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    ∃! β : Form F B 2, β.IsSmooth ∧
      Form.pullback (E := E) π β = pairedLieTwoForm κ ξ (curvatureVariationField ψ A a) := by
  apply basicTwoForm_exists_smoothDescended hπ
  have hp := pairedCurvatureVariation_horizontal_invariant ψ π hπ A a κ hκ ξ hEq
  refine ⟨pairedLieTwoForm_isSmooth κ ξ hξ _ (curvatureVariationField_smooth ψ A a), ?_, ?_⟩
  · intro p u v hu
    change κ (ξ p) (curvatureVariationField ψ A a p ![u,v]) = 0
    rw [curvatureVariationField_eval]
    exact hp.1 p ![u,v] 0 hu
  · intro g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    change κ (ξ (ψ.action g p)) (curvatureVariationField ψ A a (ψ.action g p) (fun i => dg (v i))) =
      κ (ξ p) (curvatureVariationField ψ A a p v)
    rw [curvatureVariationField_eval,curvatureVariationField_eval]
    exact hp.2 g p v

#print axioms pairedCurvatureVariation_descends_native
#print axioms curvatureVariationField_eval
#print axioms curvatureVariationField_smooth
#print axioms smoothCurvatureVariation
end CannasHarness.Smooth.Ch25Curvature

import CannasHarness.CodexAIGCChapter17NativeCompactStokes
import CannasHarness.CodexAIGCChapter17NativeKahlerJFormsFour

/-! For a closed real one-form α, the non-(1,1) components of d(J*α) vanish
in complex coordinates. The local calculation uses the real exterior
derivative and no choice of holomorphic potential. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold Topology
open Set Filter Module
namespace CannasHarness.Smooth.Ch17KahlerSurfaceAlgebra
open Ch15ChartNaturality Ch17HodgeCovector Ch17HodgeOverlap

section Constant
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem kahler_extDeriv_one_pair
    (a : V → AlternatingFiber V 1) (x : V) (ha : DifferentiableAt ℝ a x) (u v : V) :
    extDeriv a x ![u,v] =
      (fderiv ℝ a x u) ![v] - (fderiv ℝ a x v) ![u] := by
  rw [extDeriv_apply ha, Fin.sum_univ_two]
  have hzero : (0 : Fin 2).removeNth ![u,v] = (![v] : Fin 1 → V) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hone : (1 : Fin 2).removeNth ![u,v] = (![u] : Fin 1 → V) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  simp only [hzero, hone, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [fderiv_continuousAlternatingMap_apply_const_apply,
    fderiv_continuousAlternatingMap_apply_const_apply] <;> exact ha

/-- Let J₀ be a constant real-linear complex structure. An actual closed
differentiable real one-form has J₀-invariant d(J₀*α) at the given point. -/
theorem kahler_constant_d_pullOne_invariant
    (J₀ : V →L[ℝ] V) (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (a : V → AlternatingFiber V 1) (x : V) (ha : DifferentiableAt ℝ a x)
    (hc : extDeriv a x = 0) (u v : V) :
    extDeriv (fun z => (a z).compContinuousLinearMap J₀) x ![J₀ u,J₀ v] =
      extDeriv (fun z => (a z).compContinuousLinearMap J₀) x ![u,v] := by
  let T : AlternatingFiber V 1 →L[ℝ] AlternatingFiber V 1 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J₀
  have ht : DifferentiableAt ℝ (fun z => (a z).compContinuousLinearMap J₀) x :=
    T.differentiableAt.comp x ha
  have hD : fderiv ℝ (fun z => (a z).compContinuousLinearMap J₀) x =
      T.comp (fderiv ℝ a x) :=
    (T.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have hpair (s t : V) : (fderiv ℝ a x s) ![t] = (fderiv ℝ a x t) ![s] := by
    have h := kahler_extDeriv_one_pair a x ha s t
    rw [hc] at h
    change 0 = _ at h
    exact sub_eq_zero.mp h.symm
  have happly (s t : V) : (T (fderiv ℝ a x s)) ![t] =
      (fderiv ℝ a x s) ![J₀ t] := by
    apply congrArg (fderiv ℝ a x s)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hneg (W : AlternatingFiber V 1) (s : V) : W ![-s] = - W ![s] := by
    let L : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] AlternatingFiber V 1 :=
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
    obtain ⟨w,rfl⟩ := L.surjective W
    exact map_neg w s
  rw [kahler_extDeriv_one_pair _ _ ht, kahler_extDeriv_one_pair _ _ ht, hD]
  simp only [ContinuousLinearMap.comp_apply, happly, hJ₀, hneg]
  rw [hpair (J₀ u) v, hpair (J₀ v) u]
  ring

end Constant

section Chart
variable {E C M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual coefficient section obtained by pulling a real form back along
the inverse of a smooth open chart, not necessarily a preferred atlas chart. -/
def kahlerChartForm (e : OpenPartialHomeomorph M C) {k : ℕ}
    (A : Form E M k) (y : C) : AlternatingFiber C k :=
  (A (e.symm y)).compContinuousLinearMap (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm y)

set_option maxHeartbeats 900000 in
/-- Exterior differentiation in any smooth open chart is the pullback
of the literal real manifold exterior derivative. -/
theorem kahlerChart_extDeriv {k : ℕ} (e : OpenPartialHomeomorph M C)
    (hInv : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ e.symm e.target)
    (A : Form E M k) (hA : A.IsSmooth) (y : C) (hy : y ∈ e.target) :
    DifferentiableAt ℝ (kahlerChartForm e A) y ∧
      extDeriv (kahlerChartForm e A) y = kahlerChartForm e A.exteriorDerivative y := by
  let q := e.symm y
  let a := chartAt E q
  let t := e.symm.trans a
  have hq : q ∈ a.source := mem_chart_source E q
  have hyt : y ∈ t.source := by
    change y ∈ e.symm.source ∩ e.symm ⁻¹' a.source
    exact ⟨hy,hq⟩
  have hMap (z : C) (hz : z ∈ t.source) : t z ∈ a.target := a.map_source hz.2
  have hsm (z : C) (hz : z ∈ t.source) : ContDiffAt ℝ ∞ t z := by
    have h₁ := (hInv _ hz.1).contMDiffAt (e.open_target.mem_nhds hz.1)
    have h₂ := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) q) hz.2
    exact (h₂.comp z h₁).contDiffAt
  have ht (z : C) (hz : z ∈ t.source) :
      fderiv ℝ t z = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a (e.symm z)).comp
        (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z) := by
    have h₁ := (hInv _ hz.1).contMDiffAt (e.open_target.mem_nhds hz.1)
    have h₂ := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) q) hz.2
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z (h₂.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))
  have hrep {j : ℕ} (B : Form E M j) (z : C) (hz : z ∈ t.source) :
      kahlerChartForm e B z = (Form.inChart B q (t z)).compContinuousLinearMap (fderiv ℝ t z) := by
    rw [ht z hz]
    let B' (x : M) : AlternatingFiber E j := B x
    let U := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm z
    let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a (e.symm z)
    let L := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a.symm (a (e.symm z))
    have hpoint : a.symm (t z) = e.symm z := a.left_inv hz.2
    change (B' (e.symm z)).compContinuousLinearMap U =
      ((B' (a.symm (t z))).compContinuousLinearMap L).compContinuousLinearMap (D.comp U)
    rw [hpoint]
    have hLD : L.comp D = ContinuousLinearMap.id ℝ E := chartInverse_forwardDeriv q _ hz.2
    apply ContinuousAlternatingMap.ext
    intro v
    apply congrArg (B' (e.symm z))
    funext i
    exact (DFunLike.congr_fun hLD (U (v i))).symm
  let aRep := Form.inChart A q
  have haDiff : DifferentiableAt ℝ aRep (t y) :=
    ((hA q _ (hMap y hyt)).contDiffAt (a.open_target.mem_nhds (hMap y hyt))).differentiableAt (by simp)
  have haPull : DifferentiableAt ℝ
      (fun z => (aRep (t z)).compContinuousLinearMap (fderiv ℝ t z)) y := by
    have hd : DifferentiableAt ℝ (fderiv ℝ t) y :=
      ((hsm y hyt).fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt_one
    exact (haDiff.comp y ((hsm y hyt).differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap hd
  have hEq : kahlerChartForm e A =ᶠ[𝓝 y]
      (fun z => (aRep (t z)).compContinuousLinearMap (fderiv ℝ t z)) := by
    filter_upwards [t.open_source.mem_nhds hyt] with z hz
    exact hrep A z hz
  refine ⟨haPull.congr_of_eventuallyEq hEq, ?_⟩
  have hTwo : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  rw [hEq.extDeriv_eq, extDeriv_pullback haDiff (hsm y hyt) hTwo]
  rw [hrep A.exteriorDerivative y hyt, realExteriorDerivative_inChart A hA q (hMap y hyt)]
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_mem_nhds (a.open_target.mem_nhds (hMap y hyt))]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem kahler_openChart_derivatives
    (e : OpenPartialHomeomorph M C)
    (hF : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,C) ∞ e e.source)
    (hI : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ e.symm e.target) :
    e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,C) :=
  ⟨hF.mdifferentiableOn (by simp), hI.mdifferentiableOn (by simp)⟩

end Chart

section Integrable
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

set_option maxHeartbeats 900000 in
/-- For the actual integrability predicate, d(J*α) is real of type
(1,1) for any closed real smooth one-form α. The proof works in arbitrary
complex dimension and uses the complex coordinate diffeomorphisms that
the predicate supplies, not an additional assumption about the real atlas. -/
theorem kahler_Jstar_d_isRealEleven_of_integrable
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : Form E M 1) (hA : A.IsSmooth) (hc : A.exteriorDerivative = 0) :
    IsRealElevenForm J (pullOneManifold J A).exteriorDerivative := by
  intro p u v
  obtain ⟨n,e,hp,hF,hI,hJf⟩ := hJ p
  let C := EuclideanSpace ℂ (Fin n)
  let B := pullOneManifold J A
  have hBA : B.IsSmooth := pullOneManifold_isSmooth J A hA
  let I₀ : C →L[ℝ] C := Ch15Wirtinger.mulI
  have i_apply (z : C) : I₀ z = Complex.I • z := rfl
  have i_square (z : C) : I₀ (I₀ z) = -z := by
    simp [i_apply, smul_smul, Complex.I_mul_I]
  have hdi := kahler_openChart_derivatives e hF hI
  let F (q : M) : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e q
  let D (y : C) : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm y
  have hleft (q : M) (hq : q ∈ e.source) (a : E) : D (e q) (F q a) = a :=
    DFunLike.congr_fun (hdi.symm_comp_deriv hq) a
  have hright (y : C) (hy : y ∈ e.target) (a : C) : F (e.symm y) (D y a) = a :=
    DFunLike.congr_fun (hdi.comp_symm_deriv hy) a
  have hForw (q : M) (hq : q ∈ e.source) (a : E) :
      F q (J.endomorphism q a) = I₀ (F q a) := hJf q hq a
  have hBack (y : C) (hy : y ∈ e.target) (a : C) :
      D y (I₀ a) = J.endomorphism (e.symm y) (D y a) := by
    have hq : e.symm y ∈ e.source := e.map_target hy
    have h := hleft (e.symm y) hq (J.endomorphism (e.symm y) (D y a))
    rw [e.right_inv hy, hForw _ hq, hright y hy] at h
    exact h
  have hEq (y : C) (hy : y ∈ e.target) :
      kahlerChartForm e B y = (kahlerChartForm e A y).compContinuousLinearMap I₀ := by
    apply ContinuousAlternatingMap.ext
    intro z
    change A (e.symm y) (fun i => J.endomorphism (e.symm y) (D y (z i))) =
      A (e.symm y) (fun i => D y (I₀ (z i)))
    simp only [hBack y hy]
  let y := e p
  have hy : y ∈ e.target := e.map_source hp
  have hEv : kahlerChartForm e B =ᶠ[𝓝 y] (fun z =>
      (kahlerChartForm e A z).compContinuousLinearMap I₀) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact hEq z hz
  obtain ⟨ha,hdA⟩ := kahlerChart_extDeriv e hI A hA y hy
  have hz : extDeriv (kahlerChartForm e A) y = 0 := by
    rw [hdA,hc]
    rfl
  have h_const := kahler_constant_d_pullOne_invariant I₀ i_square _ y ha hz (F p u) (F p v)
  rw [← hEv.extDeriv_eq, (kahlerChart_extDeriv e hI B hBA y hy).2] at h_const
  have h_evaluation (s t : E) :
      kahlerChartForm e B.exteriorDerivative y ![F p s,F p t] =
        B.exteriorDerivative p ![s,t] := by
    have hq : e.symm y = p := e.left_inv hp
    change B.exteriorDerivative (e.symm y) (fun i => D y (![F p s,F p t] i)) =
      B.exteriorDerivative p ![s,t]
    rw [hq]
    congr 1
    funext i
    fin_cases i <;> exact hleft p hp _
  rw [← hForw p hp u, ← hForw p hp v, h_evaluation, h_evaluation] at h_const
  exact h_const

end Integrable


section Rotate
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal action on the tangent covectors is real-linear. -/
def kahlerJstarOneLinear (J : AlmostComplexStructure E M) :
    Form E M 1 →ₗ[ℝ] Form E M 1 where
  toFun := pullOneManifold J
  map_add' A B := by
    funext p
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (J.endomorphism p)).map_add (A p) (B p)
  map_smul' r A := by
    funext p
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (J.endomorphism p)).map_smul r (A p)

/-- Applying the actual J* to real one-forms twice is minus the identity. -/
theorem kahlerJstarOneLinear_square (J : AlmostComplexStructure E M) (A : Form E M 1) :
    kahlerJstarOneLinear J (kahlerJstarOneLinear J A) = -A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change A p (fun i => J.endomorphism p (J.endomorphism p (v i))) = -(A p v)
  simp only [J.square_neg]
  let L : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] AlternatingFiber E 1 :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  obtain ⟨f,hf⟩ := L.surjective (A p)
  rw [← hf]
  exact map_neg f (v 0)

end Rotate

section CompatibleMetric
open Ch17VariableHodgeStar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {n : ℕ}

/-- Smoothness of the actual Gram coefficients follows directly by writing
the chart metric as the smooth chart symplectic form evaluated on the
smooth chart complex structure. No extra metric regularity is assumed. -/
theorem kahler_metricCoefficientsSmooth_of_compatible
    (b : Basis (Fin n) ℝ E) (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M)
    (J : AlmostComplexStructure E M) (hg : IsCompatibleTriple w g J) :
    MetricCoefficientsSmooth b g.metric := by
  intro p i j
  let e := chartAt E p
  let Ω := Form.inChart w.form p
  let C := TangentEndomorphism.inChart J.endomorphism p
  have hCj : ContDiffOn ℝ ∞ (fun y => C y (b j)) e.target :=
    (J.smooth p).clm_apply contDiffOn_const
  have hterm (k : Fin n) : ContDiffOn ℝ ∞
      (fun y => b.repr (C y (b j)) k * (Ω y) ![b i,b k]) e.target := by
    let ξ : E →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
    let ψ : AlternatingFiber E 2 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E ℝ ![b i,b k]
    have h₁ : ContDiffOn ℝ ∞ (fun y => ξ (C y (b j))) e.target :=
      hCj.continuousLinearMap_comp ξ
    have h₂ : ContDiffOn ℝ ∞ (fun y => ψ (Ω y)) e.target :=
      (w.isSymplectic.1 p).continuousLinearMap_comp ψ
    exact h₁.mul h₂
  have hsm := ContDiffOn.sum (s := Finset.univ) (fun k _ => hterm k)
  refine hsm.congr (fun y hy => ?_)
  have hsum (Q : AlternatingFiber E 2) (v : E) :
      Q ![b i,v] = ∑ k, b.repr v k * Q ![b i,b k] := by
    let ψ : E →L[ℝ] ℝ := Q.toContinuousMultilinearMap.toContinuousLinearMap ![b i,0] 1
    have hψ (u : E) : ψ u = Q ![b i,u] := by
      change Q (Function.update (![b i,0] : Fin 2 → E) 1 u) = Q ![b i,u]
      congr 1
      funext k
      fin_cases k <;> simp [Function.update]
    calc
      Q ![b i,v] = ψ v := (hψ v).symm
      _ = ψ (∑ k, b.repr v k • b k) := congrArg ψ (b.sum_repr v).symm
      _ = ∑ k, b.repr v k * Q ![b i,b k] := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul,hψ]
        rfl
  let q := e.symm y
  let U := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  have hq : q ∈ e.source := e.map_target hy
  have hUD : U.comp D = ContinuousLinearMap.id ℝ E := by
    have he : e q = y := e.right_inv hy
    let K' (z : E) : E →L[ℝ] E := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z).comp D
    have hK : K' (e q) = ContinuousLinearMap.id ℝ E := chartInverse_forwardDeriv p q hq
    change K' y = ContinuousLinearMap.id ℝ E
    exact (congrArg K' he).symm.trans hK
  have hEval : U (C y (b j)) = J.endomorphism q (U (b j)) :=
    DFunLike.congr_fun hUD (J.endomorphism q (U (b j)))
  unfold metricInChart
  rw [dif_pos hy, pullMetric_apply]
  change (g.metric q).bilinear (U (b i)) (U (b j)) = ∑ k, b.repr (C y (b j)) k * (Ω y) ![b i,b k]
  rw [← hsum,hg]
  change w.form q ![U (b i), J.endomorphism q (U (b j))] =
    w.form q (fun k => U (![b i,C y (b j)] k))
  rw [← hEval]
  apply congrArg (w.form q)
  funext k
  fin_cases k <;> rfl

end CompatibleMetric

section Compact
open Ch17FlatTwoGaffney Ch17VariableHodgeStar Ch17HodgeStar
  Ch17IntegratedAdjoint Ch17ManifoldHodgeLaplacian Ch17NativeCompactStokes Ch30CartanPrincipal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
private theorem kahler_star_derivative_neg
    (A : Form K M 2) : (-A).exteriorDerivative = -A.exteriorDerivative := by
  have hs {j : ℕ} (W : Form K M j) : (-1 : ℝ) • W = -W := by
    funext p
    exact neg_one_smul ℝ (show AlternatingFiber K j from W p)
  simpa only [hs] using nativeExteriorDerivative_smul (-1 : ℝ) A

/-- Kähler-surface J* preserves the actual smooth closed and coclosed
one-forms. Differential (1,1)-type is proved from integrability and
primitivity from coclosedness. Primitive (1,1)-anti-self-duality makes
d(J*α) coclosed, and the actual compact Stokes adjoint kills this smooth
exact and coclosed two-form. -/
theorem kahler_Jstar_preserves_harmonic_one
    (b : Basis (Fin 4) ℝ K) (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M)
    (A : Form K M 1) (hA : A.IsSmooth) (hc : A.exteriorDerivative = 0)
    (hδ : manifoldMetricCodifferential b (by decide : 1≤4) g.metric A = 0) :
    (pullOneManifold J A).IsSmooth ∧ (pullOneManifold J A).exteriorDerivative = 0 ∧
      manifoldMetricCodifferential b (by decide : 1≤4) g.metric (pullOneManifold J A) = 0 := by
  have hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
  let B := pullOneManifold J A
  let T := B.exteriorDerivative
  have hB : B.IsSmooth := pullOneManifold_isSmooth J A hA
  have hT : T.IsSmooth := realExteriorDerivative_isSmooth _ hB
  have hdT : T.exteriorDerivative = 0 := nativeExteriorDerivative_squared B hB
  have hPrim : formWedge b T w.form = 0 :=
    kahler_Jstar_d_primitive_of_coclosed b w g J hg ho ha A hA hδ
  have hType : IsRealElevenForm J T := kahler_Jstar_d_isRealEleven_of_integrable J hJ A hA hc
  have hStar := manifold_kahler_primitive_eleven_star b w g J hg ho T hType hPrim
  have hδT : manifoldMetricCodifferential b (by decide : 2≤4) g.metric T = 0 := by
    have hz : (manifoldHodgeStar b (rfl : 2+2=4) g.metric T).exteriorDerivative = 0 := by
      rw [hStar,kahler_star_derivative_neg,hdT,neg_zero]
    have hz' : manifoldHodgeStar b (rfl : 3+1=4) g.metric (0 : Form K M 3) = 0 := by
      funext p
      rw [manifoldHodgeStar_at_actualTangentFrameFour]
      change coordinateHodgeStar (actualTangentFrameFour b p) (rfl : 3+1=4)
        (gramOfMetric (actualTangentFrameFour b p) (g.metric p)) (0 : AlternatingFiber K 3) = 0
      simp [coordinateHodgeStar]
    unfold manifoldMetricCodifferential
    rw [hz,hz']
    funext p
    exact smul_zero _
  exact ⟨hB,nativeCompact_exact_coclosed_eq_zero (k := 1) (l := 2) b ha (rfl : 1+(2+1)=4) g.metric hm T B hT hB rfl hδT,
    kahler_Jstar_coclosed_of_closed b w g J hg ho A hA hc⟩

open Ch17EuclideanStokes Ch17HarmonicCharacterization in
/-- In the standard Euclidean-coordinate orientation, the same real action
preserves the actual degree-one Hodge Laplacian kernel. -/
theorem kahler_Jstar_preserves_laplacian_one_kernel
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour (l2Frame 3) w.form)
    (ha : PositiveAtlas (l2Frame 3) M)
    (A : Form K M 1) (hA : A.IsSmooth)
    (hΔ : manifoldHodgeLaplacian (l2Frame 3) g.metric 1 (by decide) A = 0) :
    (pullOneManifold J A).IsSmooth ∧
      manifoldHodgeLaplacian (l2Frame 3) g.metric 1 (by decide) (pullOneManifold J A) = 0 := by
  have hm := kahler_metricCoefficientsSmooth_of_compatible (l2Frame 3) w g J hg
  obtain ⟨hd,hδ⟩ := (laplacian_eq_zero_iff_closed_coclosed g.metric ha hm
    (by decide : 1≤3+1) A hA).1 hΔ
  obtain ⟨hB,hBd,hBδ⟩ := kahler_Jstar_preserves_harmonic_one (l2Frame 3) w g J hJ hg ho ha A hA hd hδ
  exact ⟨hB,(laplacian_eq_zero_iff_closed_coclosed g.metric ha hm
    (by decide : 1≤3+1) _ hB).2 ⟨hBd,hBδ⟩⟩

end Compact

end CannasHarness.Smooth.Ch17KahlerSurfaceAlgebra

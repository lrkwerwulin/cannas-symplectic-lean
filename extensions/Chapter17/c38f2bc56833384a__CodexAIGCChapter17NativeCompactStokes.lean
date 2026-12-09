import CannasHarness.CodexAIGCChapter17NativeCubePoincare
import CannasHarness.CodexAIGCUnnumbered17WedgeCombinatorics

/-! Actual compact Stokes, top graded Leibniz, integrated adjointness and the
native smooth middle-degree Hodge Laplacian kernel on compact oriented real
four-manifolds, with a separate uniqueness result in smooth exact classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 6
noncomputable section

open Set Filter Module ContinuousAlternatingMap MeasureTheory
open scoped BigOperators ContDiff Manifold

namespace CannasHarness.Smooth.Ch17NativeCompactStokes
open Ch17HodgeStar Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17HodgePositivity Ch17IntegratedAdjoint Ch17TopFormChartIntegral Ch17TopFormPartition
  Ch17CompactTopIntegral Ch17TopIntegralPositivity Ch17NativeChartDensity
  Ch17ManifoldHodgeLaplacian Ch17CoordinateWedge Ch17WedgeLeibniz
  Ch17FlatTwoGaffney Ch30CartanPrincipal

local notation "B₄" => Basis (Fin 4) ℝ K
local notation "Alt" => NativeAlt K
local notation "λ₄" => (volume : Measure K)

private def stokesEval {k : ℕ} (v : Fin k → K) : Alt k →L[ℝ] ℝ :=
  (show Alt k →ₗ[ℝ] ℝ from
    { toFun := fun z ↦ z v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).mkContinuous (∏ i, ‖v i‖)
        (fun z ↦ (z.le_opNorm v).trans_eq (mul_comm _ _))

private theorem stokesEval_apply {k : ℕ} (v : Fin k → K) (A : Alt k) :
    stokesEval v A = A v := rfl

private theorem directional_smooth_native (v : K) {f : K → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) :=
  (hf.fderiv_right (by rw [ENat.coe_top_add_one])).clm_apply contDiff_const

/-- Scalar compact-support Stokes, by the proved line-derivative IBP
with the other factor equal to the constant function one. -/
theorem nativeIntegral_directional_eq_zero (v : K) (f : K → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x v ∂λ₄) = 0 := by
  let oneF : K → ℝ := fun _ ↦ 1
  have ho : ContDiff ℝ ∞ oneF := contDiff_const
  have hI₁ : Integrable (fun x ↦ fderiv ℝ oneF x v * f x) λ₄ :=
    ((directional_smooth_native v ho).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left
  have hI₂ : Integrable (fun x ↦ oneF x * fderiv ℝ f x v) λ₄ :=
    (ho.continuous.mul (directional_smooth_native v hf).continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v).mul_left
  have hI₀ : Integrable (fun x ↦ oneF x * f x) λ₄ :=
    (ho.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI₁ hI₂ hI₀
    (fun _ _ ↦ ho.differentiable (by simp) _) (fun _ _ ↦ hf.differentiable (by simp) _)
  simpa [oneF] using h

/-- The flat integral of the actual top exterior derivative of a compactly supported
model three-form vanishes against the fixed Euclidean Haar measure. -/
theorem nativeFlatTopStokes (b : B₄) (F : K → Alt 3)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ x, extDeriv F x b ∂λ₄) = 0 := by
  let f (i : Fin 4) (x : K) : ℝ := F x (i.removeNth b)
  have hfc (i : Fin 4) : ContDiff ℝ ∞ (f i) :=
    (stokesEval (i.removeNth b)).contDiff.comp hF
  have hcs (i : Fin 4) : HasCompactSupport (f i) :=
    hc.comp_left (g := stokesEval (i.removeNth b)) (map_zero _)
  have hD (i : Fin 4) (x : K) :
      fderiv ℝ (f i) x (b i) = fderiv ℝ F x (b i) (i.removeNth b) := by
    have h := ((stokesEval (i.removeNth b)).hasFDerivAt.comp x
      ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
    have he : fderiv ℝ (f i) x = (stokesEval (i.removeNth b)).comp (fderiv ℝ F x) := h
    exact DFunLike.congr_fun he (b i)
  let ε (i : Fin 4) : ℝ := ((-1 : ℤ)^i.val : ℤ)
  have hformula (x : K) :
      extDeriv F x b = ∑ i : Fin 4, ε i * fderiv ℝ (f i) x (b i) := by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hD,← Int.cast_smul_eq_zsmul ℝ]
    rfl
  have hi (i : Fin 4) : Integrable (fun x ↦ ε i * fderiv ℝ (f i) x (b i)) λ₄ :=
    ((directional_smooth_native (b i) (hfc i)).continuous.integrable_of_hasCompactSupport
      ((hcs i).fderiv_apply ℝ (b i))).const_mul _
  simp_rw [hformula]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul,nativeIntegral_directional_eq_zero (b i) (f i) (hfc i) (hcs i),mul_zero]


section FormLinear
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
variable {k : ℕ}

private theorem stokesChart_add (A B : Form K M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext v
  rfl

private theorem stokesChart_smul (r : ℝ) (A : Form K M k) (p : M) :
    Form.inChart (r • A) p = r • Form.inChart A p := by
  funext y
  ext v
  rfl

private theorem stokesChart_zero (p : M) :
    Form.inChart (0 : Form K M k) p = 0 := by
  funext y
  ext v
  rfl

private theorem stokesSmooth_zero : (0 : Form K M k).IsSmooth := by
  intro p
  rw [stokesChart_zero]
  exact contDiffOn_const

private theorem stokesSmooth_add (A B : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).IsSmooth := by
  intro p
  rw [stokesChart_add]
  exact (hA p).add (hB p)

private theorem stokesSmooth_smul (r : ℝ) (A : Form K M k) (hA : A.IsSmooth) :
    (r • A).IsSmooth := by
  intro p
  rw [stokesChart_smul]
  exact (hA p).const_smul r

private theorem stokesSmooth_sum {ι : Type*} (s : Finset ι) (A : ι → Form K M k)
    (hA : ∀ i ∈ s, (A i).IsSmooth) : (∑ i ∈ s, A i).IsSmooth := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (stokesSmooth_zero (M := M) (k := k))
  | insert i s hnot ih =>
    rw [Finset.sum_insert hnot]
    exact stokesSmooth_add _ _ (hA i (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)))

/-- Addition for the actual exterior derivative on smooth sections. -/
theorem nativeStokes_d_add (A B : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).exteriorDerivative = A.exteriorDerivative+B.exteriorDerivative := by
  funext p
  let s := (chartAt K p).target
  let y := chartAt K p p
  have hy : y ∈ s := (chartAt K p).map_source (mem_chart_source K p)
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt K p).open_target.uniqueDiffOn y hy
  have hne : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hda := (hA p y hy).differentiableWithinAt hne
  have hdb := (hB p y hy).differentiableWithinAt hne
  let T : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (chartAt K p) p
  change (extDerivWithin (Form.inChart (A+B) p) s y).compContinuousLinearMap T =
    (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap T +
    (extDerivWithin (Form.inChart B p) s y).compContinuousLinearMap T
  rw [stokesChart_add,extDerivWithin_add hs hda hdb]
  rfl

private theorem nativeStokes_d_smul (r : ℝ) (A : Form K M k) :
    (r • A).exteriorDerivative = r • A.exteriorDerivative := by
  funext p
  let s := (chartAt K p).target
  let y := chartAt K p p
  have hy : y ∈ s := (chartAt K p).map_source (mem_chart_source K p)
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt K p).open_target.uniqueDiffOn y hy
  let T : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (chartAt K p) p
  change (extDerivWithin (Form.inChart (r • A) p) s y).compContinuousLinearMap T =
    r • (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap T
  rw [stokesChart_smul,extDerivWithin_smul r _ hs]
  rfl

private theorem nativeStokes_d_zero : (0 : Form K M k).exteriorDerivative = 0 := by
  simpa only [zero_smul] using nativeStokes_d_smul (0:ℝ) (0 : Form K M k)

theorem nativeStokes_d_sum {ι : Type*} (s : Finset ι) (A : ι → Form K M k)
    (hA : ∀ i ∈ s, (A i).IsSmooth) :
    (∑ i ∈ s, A i).exteriorDerivative = ∑ i ∈ s, (A i).exteriorDerivative := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,nativeStokes_d_zero]
  | insert i s hnot ih =>
    rw [Finset.sum_insert hnot,Finset.sum_insert hnot]
    have hs : ∀ j ∈ s, (A j).IsSmooth := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    rw [nativeStokes_d_add _ _ (hA i (Finset.mem_insert_self _ _)) (stokesSmooth_sum s A hs),ih hs]

private theorem stokesTopCoeff_add (b : B₄) (A B : Form K M 4) (p : M) (y : K) :
    topFormCoefficient b (A+B) p y = topFormCoefficient b A p y + topFormCoefficient b B p y := by
  unfold topFormCoefficient
  rw [stokesChart_add]
  rfl

private theorem stokesTopCoeff_smul (b : B₄) (r : ℝ) (A : Form K M 4) (p : M) (y : K) :
    topFormCoefficient b (r • A) p y = r * topFormCoefficient b A p y := by
  unfold topFormCoefficient
  rw [stokesChart_smul]
  rfl

private theorem stokesTopCoeff_zero (b : B₄) (p : M) (y : K) :
    topFormCoefficient b (0 : Form K M 4) p y = 0 := by
  unfold topFormCoefficient
  rw [stokesChart_zero]
  rfl

variable [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

/-- On genuinely smooth top forms the intrinsic compact integral
is additive, with chartwise integrability supplied by the partition. -/
theorem nativeCompactTopIntegral_add (b : B₄) (ho : PositiveAtlas b M) (A B : Form K M 4)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    compactTopIntegral λ₄ b (A+B) = compactTopIntegral λ₄ b A + compactTopIntegral λ₄ b B := by
  let P := (compactChartCutoffs (E := K) (M := M)).2
  rw [compactTopIntegral_eq_partition λ₄ b ho _ (stokesSmooth_add _ _ hA hB) P,
    compactTopIntegral_eq_partition λ₄ b ho A hA P,
    compactTopIntegral_eq_partition λ₄ b ho B hB P]
  unfold finiteTopIntegral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let p := P.center i
  have ha := weighted_fullChart_integrable λ₄ b A hA p (P.weight i)
    (P.smooth i) (P.compact i) (P.subordinate i)
  have hb := weighted_fullChart_integrable λ₄ b B hB p (P.weight i)
    (P.smooth i) (P.compact i) (P.subordinate i)
  unfold topFormChartIntegral
  change IntegrableOn (fun y ↦ topFormCoefficient b (weightForm (P.weight i) A) p y)
    (chartAt K p).target λ₄ at ha
  change IntegrableOn (fun y ↦ topFormCoefficient b (weightForm (P.weight i) B) p y)
    (chartAt K p).target λ₄ at hb
  simp only [topFormCoefficient_weight] at ha hb
  simp only [topFormCoefficient_weight,stokesTopCoeff_add,mul_add]
  exact integral_add ha hb

theorem nativeCompactTopIntegral_smul (b : B₄) (ho : PositiveAtlas b M) (r : ℝ)
    (A : Form K M 4) (hA : A.IsSmooth) :
    compactTopIntegral λ₄ b (r • A) = r * compactTopIntegral λ₄ b A := by
  let P := (compactChartCutoffs (E := K) (M := M)).2
  rw [compactTopIntegral_eq_partition λ₄ b ho _ (stokesSmooth_smul r A hA) P,
    compactTopIntegral_eq_partition λ₄ b ho A hA P]
  unfold finiteTopIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold topFormChartIntegral
  simp only [topFormCoefficient_weight,stokesTopCoeff_smul]
  simp_rw [← mul_assoc,mul_comm (P.weight i _) r,mul_assoc,integral_const_mul]

theorem nativeCompactTopIntegral_zero (b : B₄) (ho : PositiveAtlas b M) :
    compactTopIntegral λ₄ b (0 : Form K M 4) = 0 := by
  simpa only [zero_smul,zero_mul] using
    nativeCompactTopIntegral_smul b ho (0:ℝ) (0 : Form K M 4) stokesSmooth_zero

theorem nativeCompactTopIntegral_sum (b : B₄) (ho : PositiveAtlas b M)
    {ι : Type*} (s : Finset ι) (A : ι → Form K M 4)
    (hA : ∀ i ∈ s, (A i).IsSmooth) :
    compactTopIntegral λ₄ b (∑ i ∈ s, A i) = ∑ i ∈ s, compactTopIntegral λ₄ b (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,nativeCompactTopIntegral_zero b ho]
  | insert i s hnot ih =>
    rw [Finset.sum_insert hnot,Finset.sum_insert hnot]
    have hs : ∀ j ∈ s, (A j).IsSmooth := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    rw [nativeCompactTopIntegral_add b ho _ _ (hA i (Finset.mem_insert_self _ _))
      (stokesSmooth_sum s A hs),ih hs]

end FormLinear

section CompactStokes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

private theorem nativeStokes_chart_zero_of_vanish {k : ℕ} (A : Form K M k) (p : M)
    {H : Set M} (hzero : ∀ x ∉ H, A x = 0) {y : K} (hy : (chartAt K p).symm y ∉ H) :
    Form.inChart A p y = 0 := by
  unfold Form.inChart Form.pullback
  rw [hzero _ hy]
  rfl

/-- The actual exterior derivative is local: vanishing off a closed
manifold set implies its derivative vanishes off the same set. -/
theorem nativeStokes_d_vanish_of_closed {k : ℕ} (A : Form K M k)
    {H : Set M} (hH : IsClosed H) (hzero : ∀ x ∉ H, A x = 0) :
    ∀ x ∉ H, A.exteriorDerivative x = 0 := by
  intro x hx
  let e := chartAt K x
  let y := e x
  have hxs : x ∈ e.source := mem_chart_source K x
  have hyt : y ∈ e.target := e.map_source hxs
  have hcont : ContinuousAt e.symm y :=
    (e.continuousOn_symm y hyt).continuousAt (e.open_target.mem_nhds hyt)
  have hx' : e.symm y ∈ Hᶜ := by rw [e.left_inv hxs]; exact hx
  have he : ∀ᶠ z in nhds y, e.symm z ∈ Hᶜ := hcont (hH.isOpen_compl.mem_nhds hx')
  have hz : Form.inChart A x =ᶠ[nhds y] (fun _ : K ↦ (0 : Alt k)) := by
    filter_upwards [he] with z hZ
    exact nativeStokes_chart_zero_of_vanish A x hzero hZ
  change (extDerivWithin (Form.inChart A x) e.target y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e x) = 0
  rw [extDerivWithin,fderivWithin_of_isOpen e.open_target hyt,hz.fderiv_eq]
  simp [← alternatizeUncurryFinCLM_apply]
  ext v
  rfl

private theorem extension_eq_chart_near {k : ℕ} (A : Form K M k) (p : M)
    {y : K} (hy : y ∈ (chartAt K p).target) :
    (chartAt K p).target.indicator (Form.inChart A p) =ᶠ[nhds y] Form.inChart A p := by
  filter_upwards [(chartAt K p).open_target.mem_nhds hy] with z hz
  exact indicator_of_mem hz _

private theorem chart_extension_smooth_compact {k : ℕ} (A : Form K M k) (hA : A.IsSmooth)
    (p : M) {H : Set M} (hH : IsCompact H) (hs : H ⊆ (chartAt K p).source)
    (hzero : ∀ x ∉ H, A x = 0) :
    let F := (chartAt K p).target.indicator (Form.inChart A p)
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ (chartAt K p).target := by
  let e := chartAt K p
  let F := e.target.indicator (Form.inChart A p)
  let Q := e '' H
  have hQ : IsCompact Q := hH.image_of_continuousOn (e.continuousOn.mono hs)
  have hQt : Q ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hs hx)
  have hSupp : Function.support F ⊆ Q := by
    intro y hy
    by_contra hno
    apply hy
    by_cases hyt : y ∈ e.target
    · have hyn : e.symm y ∉ H := fun hz ↦ hno ⟨e.symm y,hz,e.right_inv hyt⟩
      exact (indicator_of_mem hyt _).trans (nativeStokes_chart_zero_of_vanish A p hzero hyn)
    · exact indicator_of_notMem hyt _
  have ht : tsupport F ⊆ Q := closure_minimal hSupp hQ.isClosed
  refine ⟨?_,hQ.of_isClosed_subset isClosed_closure ht,ht.trans hQt⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · exact ((hA p y hy).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq
      (extension_eq_chart_near A p hy)
  · have hny : y ∉ tsupport F := fun hh ↦ hy (hQt (ht hh))
    rw [notMem_tsupport_iff_eventuallyEq] at hny
    exact contDiffAt_const.congr_of_eventuallyEq hny

variable [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

/-- Single-chart Stokes, obtained by extending the chart coefficients by
zero and applying actual flat Stokes. The native compact partition integral
is used unchanged. -/
theorem nativeCompactTopStokes_singleChart (b : B₄) (ho : PositiveAtlas b M)
    (A : Form K M 3) (hA : A.IsSmooth) (p : M) {H : Set M}
    (hH : IsCompact H) (hsub : H ⊆ (chartAt K p).source) (hzero : ∀ x ∉ H, A x = 0) :
    compactTopIntegral λ₄ b A.exteriorDerivative = 0 := by
  let e := chartAt K p
  let F := e.target.indicator (Form.inChart A p)
  obtain ⟨hF,hFc,hFt⟩ := chart_extension_smooth_compact A hA p hH hsub hzero
  have hDA := realExteriorDerivative_isSmooth A hA
  have hDZ := nativeStokes_d_vanish_of_closed A hH.isClosed hzero
  rw [compactTopIntegral_eq_singleChart λ₄ b ho _ hDA p hH hsub hDZ]
  have hcoeff (y : K) (hy : y ∈ e.target) :
      topFormCoefficient b A.exteriorDerivative p y = extDeriv F y b := by
    rw [topFormCoefficient,realExteriorDerivative_inChart A hA p hy]
    have hFD : fderiv ℝ F y = fderiv ℝ (Form.inChart A p) y :=
      (extension_eq_chart_near A p hy).fderiv_eq
    rw [extDerivWithin,extDeriv,fderivWithin_of_isOpen e.open_target hy,hFD]
  have hz (y : K) (hy : y ∉ e.target) : extDeriv F y b = 0 := by
    have hny : y ∉ tsupport F := fun hh ↦ hy (hFt hh)
    rw [notMem_tsupport_iff_eventuallyEq] at hny
    rw [extDeriv,hny.fderiv_eq]
    simp [← alternatizeUncurryFinCLM_apply]
  unfold topFormChartIntegral
  rw [setIntegral_congr_fun e.open_target.measurableSet hcoeff,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact nativeFlatTopStokes b F hF hFc

/-- Actual oriented, boundaryless compact Stokes in real dimension four,
for the genuine native exterior derivative and the partition-independent
compact top integral. -/
theorem nativeCompactTopStokes (b : B₄) (ho : PositiveAtlas b M)
    (A : Form K M 3) (hA : A.IsSmooth) :
    compactTopIntegral λ₄ b A.exteriorDerivative = 0 := by
  classical
  let P := (compactChartCutoffs (E := K) (M := M)).2
  let B (i : _) := weightForm (P.weight i) A
  have hB (i : _) : (B i).IsSmooth := weightForm_isSmooth _ (P.smooth i) A hA
  have hsplit : A = ∑ i, B i := by
    funext x
    simp only [Finset.sum_apply,B,weightForm]
    rw [← Finset.sum_smul,P.total,one_smul]
  rw [hsplit,nativeStokes_d_sum _ _ (fun i _ ↦ hB i)]
  rw [nativeCompactTopIntegral_sum b ho _ _ (fun i _ ↦ realExteriorDerivative_isSmooth _ (hB i))]
  apply Finset.sum_eq_zero
  intro i _
  apply nativeCompactTopStokes_singleChart b ho (B i) (hB i) (P.center i)
    (P.compact i) (P.subordinate i)
  intro x hx
  have hfx : P.weight i x = 0 :=
    Function.notMem_support.1 (fun h ↦ hx (subset_tsupport (P.weight i) h))
  simp [B,weightForm,hfx]

end CompactStokes


section LeibnizAlgebra
variable {k l : ℕ}

private def stokesRegradeAlt {k l : ℕ} (h : k=l) (A : Alt k) : Alt l := h ▸ A

private theorem stokesRegradeAlt_apply {k l : ℕ} (h : k=l) (A : Alt k) (v : Fin l → K) :
    stokesRegradeAlt h A v = A (v ∘ finCongr h) := by
  subst l
  rfl

/-- Encoding actual alternating covectors into the exterior algebra.
The degree piece and its inclusion are genuine, not formal tags. -/
def nativeStokesCode (b : B₄) (n : ℕ) : Alt n →ₗ[ℝ] ExteriorAlgebra ℝ K :=
  (Wedge n K).subtype.comp (exteriorEquivCAM b n).symm.toLinearMap

theorem nativeStokesCode_injective (b : B₄) (n : ℕ) :
    Function.Injective (nativeStokesCode b n) :=
  Subtype.val_injective.comp (exteriorEquivCAM b n).symm.injective

private theorem stokesCode_regrade (b : B₄) (h : k=l) (A : Alt k) :
    nativeStokesCode b l (stokesRegradeAlt h A) = nativeStokesCode b k A := by
  subst l
  rfl

/-- The native shuffle multiplication is the product of the two
encodings in Mathlib's true exterior algebra. -/
theorem nativeStokesCode_wedge (b : B₄) (A : Alt k) (B : Alt l) :
    nativeStokesCode b (k+l) (wedgeCAM b A B) =
      nativeStokesCode b k A * nativeStokesCode b l B := by
  have h := exteriorEquivCAM_wedge_mul b ((exteriorEquivCAM b k).symm A)
    ((exteriorEquivCAM b l).symm B)
  simpa only [LinearEquiv.apply_symm_apply,nativeStokesCode,LinearMap.comp_apply,
    LinearEquiv.coe_coe,Submodule.subtype_apply] using h

private theorem stokesExterior_graded_comm (b : B₄) (X : Wedge k K) (Y : Wedge l K) :
    (X : ExteriorAlgebra ℝ K) * (Y : ExteriorAlgebra ℝ K) =
      ((-1 : ℝ)^(k*l)) • ((Y : ExteriorAlgebra ℝ K) * (X : ExteriorAlgebra ℝ K)) := by
  let ε : ℝ := (-1:ℝ)^(k*l)
  let L : Wedge k K →ₗ[ℝ] Wedge l K →ₗ[ℝ] ExteriorAlgebra ℝ K :=
    LinearMap.mk₂ ℝ (fun U V ↦ (U : ExteriorAlgebra ℝ K) * (V : ExteriorAlgebra ℝ K))
      (by intros; simp [add_mul])
      (by intros; simp [Algebra.smul_mul_assoc])
      (by intros; simp [mul_add])
      (by intros; simp [Algebra.mul_smul_comm])
  let R : Wedge k K →ₗ[ℝ] Wedge l K →ₗ[ℝ] ExteriorAlgebra ℝ K :=
    LinearMap.mk₂ ℝ (fun U V ↦ ε • ((V : ExteriorAlgebra ℝ K) * (U : ExteriorAlgebra ℝ K)))
      (by intros; simp [mul_add,smul_add])
      (by intros; simp [Algebra.mul_smul_comm,smul_smul,mul_comm])
      (by intros; simp [add_mul,smul_add])
      (by intros; simp [Algebra.smul_mul_assoc,smul_smul,mul_comm])
  have h : L = R := by
    apply (b.exteriorPower k).ext
    intro I
    apply (b.exteriorPower l).ext
    intro J
    change (b.exteriorPower k I : ExteriorAlgebra ℝ K) *
      (b.exteriorPower l J : ExteriorAlgebra ℝ K) =
      ε • ((b.exteriorPower l J : ExteriorAlgebra ℝ K) *
        (b.exteriorPower k I : ExteriorAlgebra ℝ K))
    simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family_apply_coe,
      ExteriorAlgebra.ιMulti_family]
    exact wedge_graded_comm _ _
  exact DFunLike.congr_fun (DFunLike.congr_fun h X) Y

theorem nativeStokesCode_graded_comm (b : B₄) (A : Alt k) (B : Alt l) :
    nativeStokesCode b k A * nativeStokesCode b l B =
      ((-1 : ℝ)^(k*l)) • (nativeStokesCode b l B * nativeStokesCode b k A) :=
  stokesExterior_graded_comm b ((exteriorEquivCAM b k).symm A) ((exteriorEquivCAM b l).symm B)

private def stokesDCov (b : B₄) (i : Fin 4) : Alt 1 :=
  degreeOne ((b.coord i).toContinuousLinearMap)

/-- Actual coordinate expansion dF = sum dx_i wedge ∂_i F of the
native exterior derivative. The equality is proved by expanding
the vector in each new derivative slot in the genuine model basis. -/
theorem nativeStokes_extDerivWithin_coordinates (b : B₄) (F : K → Alt k) (s : Set K) (x : K) :
    extDerivWithin F s x = ∑ i : Fin 4,
      stokesRegradeAlt (Nat.add_comm 1 k)
        (wedgeCAM b (stokesDCov b i) (fderivWithin ℝ F s x (b i))) := by
  ext v
  rw [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousAlternatingMap.sum_apply]
  simp_rw [stokesRegradeAlt_apply,stokesDCov,wedgeCAM_one_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum]
  congr 1
  let D := fderivWithin ℝ F s x
  calc
    D (v j) (j.removeNth v) = D (∑ i : Fin 4, b.repr (v j) i • b i) (j.removeNth v) :=
      congrArg (fun w : K ↦ D w (j.removeNth v)) (b.sum_repr (v j)).symm
    _ = _ := by
      simp only [_root_.map_sum,_root_.map_smul,ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply,smul_eq_mul]
      rfl

private theorem stokesCode_D (b : B₄) (F : K → Alt k) (s : Set K) (x : K) :
    nativeStokesCode b (k+1) (extDerivWithin F s x) =
      ∑ i : Fin 4, nativeStokesCode b 1 (stokesDCov b i) *
        nativeStokesCode b k (fderivWithin ℝ F s x (b i)) := by
  rw [nativeStokes_extDerivWithin_coordinates b]
  simp only [_root_.map_sum,stokesCode_regrade,nativeStokesCode_wedge]

/-- Actual graded Leibniz before transport to a chosen output degree.
Associativity is actual exterior algebra associativity, and moving
the degree-one generator past A gives the genuine (-1)^k sign. -/
theorem nativeStokesCode_extDerivWithin_wedge (b : B₄) (A : K → Alt k) (B : K → Alt l)
    {s : Set K} {x : K} (hA : DifferentiableWithinAt ℝ A s x)
    (hB : DifferentiableWithinAt ℝ B s x) (hs : UniqueDiffWithinAt ℝ s x) :
    nativeStokesCode b ((k+l)+1) (extDerivWithin (fun y ↦ wedgeCAM b (A y) (B y)) s x) =
      nativeStokesCode b (k+1) (extDerivWithin A s x) * nativeStokesCode b l (B x) +
        ((-1 : ℝ)^k) • (nativeStokesCode b k (A x) *
          nativeStokesCode b (l+1) (extDerivWithin B s x)) := by
  simp only [stokesCode_D,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderivWithin_wedgeCAM b A B hA hB hs,_root_.map_add,nativeStokesCode_wedge,nativeStokesCode_wedge,mul_add]
  congr 1
  · rw [mul_assoc]
  · have hcomm := nativeStokesCode_graded_comm b (stokesDCov b i) (A x)
    simp only [one_mul] at hcomm
    rw [← mul_assoc,hcomm,Algebra.smul_mul_assoc,mul_assoc]

end LeibnizAlgebra


section GlobalLeibniz
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {k l q j : ℕ}

private theorem stokesChart_regrade (h : j=q) (A : Form K M j) (p : M) (y : K) :
    Form.inChart (regradeForm h A) p y = stokesRegradeAlt h (Form.inChart A p y) := by
  subst q
  rfl

variable [IsManifold 𝓘(ℝ,K) ∞ M]

/-- The previously stated top-degree graded Leibniz premise is now a
theorem for the actual four-dimensional model and original shuffle wedge. -/
theorem nativeTopGradedLeibniz_four (b : B₄) : TopGradedLeibniz (M := M) b := by
  intro k l h A B hA hB
  have hW := formWedge_isSmooth b A B hA hB
  apply form_eq_of_inChart
  intro p y hy
  apply nativeStokesCode_injective b 4
  simp only [formWedgeTo,stokesChart_add,Pi.add_apply,stokesChart_smul,Pi.smul_apply,
    stokesChart_regrade,stokesCode_regrade,_root_.map_add,_root_.map_smul,
    formWedge_inChart,nativeStokesCode_wedge]
  rw [realExteriorDerivative_inChart _ hW p hy,
    realExteriorDerivative_inChart A hA p hy,realExteriorDerivative_inChart B hB p hy]
  have hp : Form.inChart (formWedge b A B) p =
      fun z ↦ wedgeCAM b (Form.inChart A p z) (Form.inChart B p z) :=
    funext (formWedge_inChart b A B p)
  rw [hp]
  have hne : (∞ : ℕ∞ω) ≠ 0 := by decide
  exact nativeStokesCode_extDerivWithin_wedge b _ _
    ((hA p y hy).differentiableWithinAt hne) ((hB p y hy).differentiableWithinAt hne)
    ((chartAt K p).open_target.uniqueDiffOn y hy)

end GlobalLeibniz

section Adjoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {k l q : ℕ}

private theorem nativeWedgeTo_add_right (b : B₄) (h : k+l=q) (A : Form K M k)
    (B C : Form K M l) :
    formWedgeTo b h A (B+C) = formWedgeTo b h A B + formWedgeTo b h A C := by
  subst q
  funext x
  let U : Alt k := A x
  let V : Alt l := B x
  let W : Alt l := C x
  change wedgeCAM b U (V+W) = wedgeCAM b U V+wedgeCAM b U W
  apply nativeStokesCode_injective b (k+l)
  simp only [nativeStokesCode_wedge,_root_.map_add,mul_add]

private theorem nativeWedgeTo_smul_right (b : B₄) (h : k+l=q) (r : ℝ)
    (A : Form K M k) (B : Form K M l) :
    formWedgeTo b h A (r • B) = r • formWedgeTo b h A B := by
  subst q
  funext x
  let U : Alt k := A x
  let V : Alt l := B x
  change wedgeCAM b U (r • V) = r • wedgeCAM b U V
  apply nativeStokesCode_injective b (k+l)
  simp only [nativeStokesCode_wedge,_root_.map_smul,Algebra.mul_smul_comm]

private theorem nativeWedgeTo_zero_right (b : B₄) (h : k+l=q) (A : Form K M k) :
    formWedgeTo b h A (0 : Form K M l) = 0 := by
  simpa only [zero_smul] using nativeWedgeTo_smul_right b h (0:ℝ) A (0 : Form K M l)

private theorem nativeCoordStar_add (b : B₄) (h : k+l=4) (G : MetricMatrix 4) (A B : Alt k) :
    coordinateHodgeStar b h G (A+B) =
      coordinateHodgeStar b h G A + coordinateHodgeStar b h G B := by
  simp only [coordinateHodgeStar,ContinuousAlternatingMap.add_apply,mul_add,
    Finset.sum_add_distrib,add_smul,smul_add]

private theorem nativeCoordStar_zero (b : B₄) (h : k+l=4) (G : MetricMatrix 4) :
    coordinateHodgeStar b h G (0 : Alt k) = 0 := by
  simp [coordinateHodgeStar]

variable [IsManifold 𝓘(ℝ,K) ∞ M]

private theorem nativeStokesStar_add (b : B₄) (h : k+l=4) (g : RiemannianMetric K M)
    (A B : Form K M k) :
    manifoldHodgeStar b h g (A+B) = manifoldHodgeStar b h g A + manifoldHodgeStar b h g B := by
  funext p
  unfold manifoldHodgeStar starInChart
  rw [stokesChart_add]
  change (coordinateHodgeStar b h _ (Form.inChart A p (chartAt K p p) +
    Form.inChart B p (chartAt K p p))).compContinuousLinearMap _ = _
  rw [nativeCoordStar_add]
  rfl

private theorem nativeStokesStar_zero (b : B₄) (h : k+l=4) (g : RiemannianMetric K M) :
    manifoldHodgeStar b h g (0 : Form K M k) = 0 := by
  funext p
  unfold manifoldHodgeStar starInChart
  rw [stokesChart_zero]
  change (coordinateHodgeStar b h _ 0).compContinuousLinearMap _ = _
  rw [nativeCoordStar_zero]
  rfl

variable [T2Space M] [CompactSpace M]

/-- Actual compact Stokes at any presentation of degree three. -/
theorem nativeCompactTopStokes_regrade (b : B₄) (ho : PositiveAtlas b M)
    {j : ℕ} (h : j+1=4) (A : Form K M j) (hA : A.IsSmooth) :
    compactTopIntegral λ₄ b (regradeForm h A.exteriorDerivative) = 0 := by
  have hj : j=3 := by omega
  subst j
  exact nativeCompactTopStokes b ho A hA

private theorem nativeStokes_consecutive_sign (k : ℕ) :
    (-1 : ℝ)^k * (-1 : ℝ)^(k+1) = -1 := by
  rw [pow_succ,← mul_assoc,← mul_pow]
  norm_num

/-- The actual native compact integrated codifferential is adjoint to
the exterior derivative, with the real compact integral. Both the Stokes
and graded Leibniz premises are discharged by the proofs above. -/
theorem nativeCompactHodgePairing_adjoint (b : B₄) (ho : PositiveAtlas b M)
    (h : k+(l+1)=4) (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M k) (B : Form K M (k+1)) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    compactHodgePairing λ₄ b (show (k+1)+l=4 by omega) g A.exteriorDerivative B =
      compactHodgePairing λ₄ b h g A (manifoldMetricCodifferential b (by omega) g B) := by
  let h₁ : (k+1)+l=4 := by omega
  let Bstar := manifoldHodgeStar b h₁ g B
  have hs : Bstar.IsSmooth := manifoldHodgeStar_isSmooth b ho h₁ g hg B hB
  have hz := nativeCompactTopStokes_regrade b ho (show k+l+1=4 by omega)
    (formWedge b A Bstar) (formWedge_isSmooth b A Bstar hA hs)
  have hL := nativeTopGradedLeibniz_four (M := M) b h A Bstar hA hs
  rw [hL] at hz
  have hds : Bstar.exteriorDerivative =
      ((-1 : ℝ)^(k+1)) • manifoldHodgeStar b h g (manifoldMetricCodifferential b (by omega) g B) :=
    manifoldD_star b g ho h₁ B
  rw [hds,nativeWedgeTo_smul_right,smul_smul,nativeStokes_consecutive_sign] at hz
  let D := manifoldMetricCodifferential b (by omega : k+1≤4) g B
  let P := formWedgeTo b h₁ A.exteriorDerivative Bstar
  let Q := formWedgeTo b h A (manifoldHodgeStar b h g D)
  have hPs : P.IsSmooth := formWedgeTo_isSmooth b h₁ _ _ (realExteriorDerivative_isSmooth A hA) hs
  have hDs : D.IsSmooth := manifoldMetricCodifferential_isSmooth b ho _ g hg B hB
  have hQs : Q.IsSmooth := formWedgeTo_isSmooth b h _ _ hA
    (manifoldHodgeStar_isSmooth b ho h g hg D hDs)
  change compactTopIntegral λ₄ b (P+(-1:ℝ) • Q) = 0 at hz
  rw [nativeCompactTopIntegral_add b ho _ _ hPs (stokesSmooth_smul _ _ hQs),
    nativeCompactTopIntegral_smul b ho (-1) Q hQs] at hz
  change compactTopIntegral λ₄ b P = compactTopIntegral λ₄ b Q
  linarith

theorem nativeCompactHodgePairing_add_right (b : B₄) (ho : PositiveAtlas b M)
    (h : k+l=4) (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A B C : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth) (hC : C.IsSmooth) :
    compactHodgePairing λ₄ b h g A (B+C) =
      compactHodgePairing λ₄ b h g A B + compactHodgePairing λ₄ b h g A C := by
  unfold compactHodgePairing
  rw [nativeStokesStar_add,nativeWedgeTo_add_right]
  exact nativeCompactTopIntegral_add b ho _ _
    (formWedgeTo_isSmooth b h _ _ hA (manifoldHodgeStar_isSmooth b ho h g hg B hB))
    (formWedgeTo_isSmooth b h _ _ hA (manifoldHodgeStar_isSmooth b ho h g hg C hC))

theorem nativeCompactHodgePairing_zero_right (b : B₄) (ho : PositiveAtlas b M)
    (h : k+l=4) (g : RiemannianMetric K M) (A : Form K M k) :
    compactHodgePairing λ₄ b h g A 0 = 0 := by
  unfold compactHodgePairing
  rw [nativeStokesStar_zero,nativeWedgeTo_zero_right,nativeCompactTopIntegral_zero b ho]

end Adjoint


section LaplaceKernel
open Ch17NativeCubePoincare
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

private theorem nativeStokes_delta_zero (b : B₄) (g : RiemannianMetric K M)
    {k : ℕ} (hk : k+1≤4) :
    manifoldMetricCodifferential b hk g (0 : Form K M (k+1)) = 0 := by
  unfold manifoldMetricCodifferential
  rw [nativeStokesStar_zero,nativeStokes_d_zero,nativeStokesStar_zero]
  funext x
  simp

private theorem stokesTwoBound : (2:ℕ) ≤ 4 := by decide
private theorem stokesThreeBound : (3:ℕ) ≤ 4 := by decide

variable [T2Space M] [CompactSpace M]

/-- The actual compact energy identity in middle degree, using the
native exterior derivative, codifferential, and Hodge Laplacian. -/
theorem nativeHodgeLaplacian_two_energy (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) :
    compactHodgePairing λ₄ b (rfl : 2+2=4) g A
      (manifoldHodgeLaplacian b g 2 stokesTwoBound A) =
      compactHodgePairing λ₄ b (rfl : 3+1=4) g A.exteriorDerivative A.exteriorDerivative +
      compactHodgePairing λ₄ b (rfl : 1+3=4) g
        (manifoldMetricCodifferential b (k := 1) stokesTwoBound g A)
        (manifoldMetricCodifferential b (k := 1) stokesTwoBound g A) := by
  let D := A.exteriorDerivative
  let E := manifoldMetricCodifferential b (k := 1) stokesTwoBound g A
  have hD : D.IsSmooth := realExteriorDerivative_isSmooth A hA
  have hE : E.IsSmooth := manifoldMetricCodifferential_isSmooth b ho stokesTwoBound g hg A hA
  have hE' : E.exteriorDerivative.IsSmooth := realExteriorDerivative_isSmooth E hE
  have hD' : (manifoldMetricCodifferential b (k := 2) stokesThreeBound g D).IsSmooth :=
    manifoldMetricCodifferential_isSmooth b ho stokesThreeBound g hg D hD
  have hLap : manifoldHodgeLaplacian b g 2 stokesTwoBound A =
      E.exteriorDerivative + manifoldMetricCodifferential b (k := 2) stokesThreeBound g D :=
    manifoldLaplacian_positive_eq b g (k := 1) stokesThreeBound A
  have h1 := nativeCompactHodgePairing_adjoint (k := 1) (l := 2) b ho (rfl : 1+(2+1)=4)
    g hg E A hE hA
  have h2 := nativeCompactHodgePairing_adjoint (k := 2) (l := 1) b ho (rfl : 2+(1+1)=4)
    g hg A D hA hD
  rw [hLap,nativeCompactHodgePairing_add_right b ho _ g hg _ _ _ hA hE' hD']
  rw [compactHodgePairing_symm λ₄ b ho (rfl : 2+2=4) g A E.exteriorDerivative]
  change compactHodgePairing λ₄ b (rfl : 2+2=4) g E.exteriorDerivative A +
    compactHodgePairing λ₄ b (rfl : 2+2=4) g A
      (manifoldMetricCodifferential b (k := 2) stokesThreeBound g D) =
    compactHodgePairing λ₄ b (rfl : 3+1=4) g D D +
      compactHodgePairing λ₄ b (rfl : 1+3=4) g E E
  have hδ :
      compactHodgePairing λ₄ b (rfl : 2+2=4) g E.exteriorDerivative A =
        compactHodgePairing λ₄ b (rfl : 1+3=4) g E E := h1
  have hd :
      compactHodgePairing λ₄ b (rfl : 3+1=4) g D D =
        compactHodgePairing λ₄ b (rfl : 2+2=4) g A
          (manifoldMetricCodifferential b (k := 2) stokesThreeBound g D) := h2
  rw [hδ,← hd,add_comm]

/-- On actual native smooth two-forms, the compact Hodge Laplacian
kernel is exactly the closed and coclosed intersection. -/
theorem nativeHodgeLaplacian_two_eq_zero_iff (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) :
    manifoldHodgeLaplacian b g 2 stokesTwoBound A = 0 ↔
      A.exteriorDerivative = 0 ∧
        manifoldMetricCodifferential b (k := 1) stokesTwoBound g A = 0 := by
  let D := A.exteriorDerivative
  let E := manifoldMetricCodifferential b (k := 1) stokesTwoBound g A
  constructor
  · intro hΔ
    have hD : D.IsSmooth := realExteriorDerivative_isSmooth A hA
    have hE : E.IsSmooth := manifoldMetricCodifferential_isSmooth b ho stokesTwoBound g hg A hA
    have he := nativeHodgeLaplacian_two_energy b ho g hg A hA
    rw [hΔ,nativeCompactHodgePairing_zero_right b ho] at he
    have hzero : 0 = compactHodgePairing λ₄ b (rfl : 3+1=4) g D D +
      compactHodgePairing λ₄ b (rfl : 1+3=4) g E E := he
    have hD0 := compactHodgePairing_self_nonneg λ₄ b ho (rfl : 3+1=4) g hg D hD
    have hE0 := compactHodgePairing_self_nonneg λ₄ b ho (rfl : 1+3=4) g hg E hE
    constructor
    · by_contra hd
      have hp := compactHodgePairing_self_pos λ₄ b ho (rfl : 3+1=4) g hg D hD hd
      linarith
    · by_contra hd
      have hp := compactHodgePairing_self_pos λ₄ b ho (rfl : 1+3=4) g hg E hE hd
      linarith
  · rintro ⟨hD,hE⟩
    have hLap : manifoldHodgeLaplacian b g 2 stokesTwoBound A =
        E.exteriorDerivative + manifoldMetricCodifferential b (k := 2) stokesThreeBound g D :=
      manifoldLaplacian_positive_eq b g (k := 1) stokesThreeBound A
    change D = 0 at hD
    change E = 0 at hE
    rw [hLap,hD,hE,nativeStokes_d_zero,nativeStokes_delta_zero,add_zero]

/-- The real submodule cut out by smoothness and the actual degree-two
Hodge Laplacian kernel. Its closure uses the established kernel equality. -/
def nativeSmoothLaplaceTwoKernel (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    Submodule ℝ (Form K M 2) := nativeHarmonicTwoSubmodule b ho g hg

theorem mem_nativeSmoothLaplaceTwoKernel (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (A : Form K M 2) :
    A ∈ nativeSmoothLaplaceTwoKernel b ho g hg ↔
      A.IsSmooth ∧ manifoldHodgeLaplacian b g 2 stokesTwoBound A = 0 := by
  change A ∈ nativeHarmonicTwoSubmodule b ho g hg ↔ _
  rw [mem_nativeHarmonicTwoSubmodule]
  constructor
  · rintro ⟨hs,hD,hE⟩
    exact ⟨hs,(nativeHodgeLaplacian_two_eq_zero_iff b ho g hg A hs).2 ⟨hD,hE⟩⟩
  · rintro ⟨hs,hL⟩
    exact ⟨hs,(nativeHodgeLaplacian_two_eq_zero_iff b ho g hg A hs).1 hL⟩

/-- Actual finite dimensionality of the genuine degree-two compact
Hodge Laplacian kernel, by the previous proved finite moment theorem. -/
theorem nativeSmoothLaplaceTwoKernel_finiteDimensional (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    FiniteDimensional ℝ (nativeSmoothLaplaceTwoKernel b ho g hg) :=
  nativeHarmonicTwo_finiteDimensional b ho g hg

end LaplaceKernel


section IntegralExtension
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- The real linear subspace of genuine smooth top forms. -/
def nativeSmoothTopForms : Submodule ℝ (Form K M 4) where
  carrier := {A | A.IsSmooth}
  zero_mem' := stokesSmooth_zero
  add_mem' := fun {A B} ↦ stokesSmooth_add A B
  smul_mem' := fun r A ↦ stokesSmooth_smul r A

private theorem stokesSmooth_regrade {j q : ℕ} (h : j=q) (A : Form K M j) (hA : A.IsSmooth) :
    (regradeForm h A).IsSmooth := by
  subst q
  exact hA

variable [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

/-- The literal compact integral as a real linear map on smooth forms.
We do not assert linearity of Bochner integration on nonsmooth forms. -/
def nativeCompactTopIntegral_smoothLinear (b : B₄) (ho : PositiveAtlas b M) :
    nativeSmoothTopForms (M := M) →ₗ[ℝ] ℝ where
  toFun A := compactTopIntegral λ₄ b A.val
  map_add' A B := nativeCompactTopIntegral_add b ho A.val B.val A.property B.property
  map_smul' r A := nativeCompactTopIntegral_smul b ho r A.val A.property

/-- A real-linear extension to arbitrary native sections agrees with
the true compact integral on smooth top forms. Compact Stokes now
proves the exact older VanishesOnExactTop premise for this extension.
No analytic interpretation on arbitrary nonsmooth sections is claimed. -/
theorem nativeCompactTopIntegral_exists_stokes_extension (b : B₄) (ho : PositiveAtlas b M) :
    ∃ I : TopFormIntegral K M 4,
      (∀ A : Form K M 4, A.IsSmooth → I A = compactTopIntegral λ₄ b A) ∧
        VanishesOnExactTop I := by
  obtain ⟨I,hI⟩ := (nativeCompactTopIntegral_smoothLinear b ho).exists_extend
  have he (A : Form K M 4) (hA : A.IsSmooth) : I A = compactTopIntegral λ₄ b A :=
    DFunLike.congr_fun hI ⟨A,hA⟩
  refine ⟨I,he,?_⟩
  intro j hj A hA
  rw [he _ (stokesSmooth_regrade hj _ (realExteriorDerivative_isSmooth A hA))]
  exact nativeCompactTopStokes_regrade b ho hj A hA

end IntegralExtension


section HarmonicUniqueness
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] {k l : ℕ}

/-- An actual smooth exact and coclosed form is zero. In particular, a
smooth de Rham class has at most one harmonic representative. -/
theorem nativeCompact_exact_coclosed_eq_zero (b : B₄) (ho : PositiveAtlas b M)
    (h : k+(l+1)=4) (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M (k+1)) (B : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth)
    (hEq : B.exteriorDerivative = A)
    (hδ : manifoldMetricCodifferential b (by omega : k+1≤4) g A = 0) :
    A = 0 := by
  have hI := nativeCompactHodgePairing_adjoint b ho h g hg B A hB hA
  rw [hEq,hδ,nativeCompactHodgePairing_zero_right b ho] at hI
  by_contra hAn
  exact (ne_of_gt (compactHodgePairing_self_pos λ₄ b ho
    (show (k+1)+l=4 by omega) g hg A hA hAn)) hI

/-- Uniqueness in a smooth exact class, stated using the true compact
middle-degree Laplacian kernel and literal smooth primitive. -/
theorem nativeSmoothLaplaceTwoKernel_unique_in_exact_class (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A B : Form K M 2)
    (hA : A ∈ nativeSmoothLaplaceTwoKernel b ho g hg)
    (hB : B ∈ nativeSmoothLaplaceTwoKernel b ho g hg)
    (η : Form K M 1) (hη : η.IsSmooth) (hEq : η.exteriorDerivative = A-B) :
    A = B := by
  have hAB : A-B ∈ nativeSmoothLaplaceTwoKernel b ho g hg :=
    (nativeSmoothLaplaceTwoKernel b ho g hg).sub_mem hA hB
  obtain ⟨hs,hΔ⟩ := (mem_nativeSmoothLaplaceTwoKernel b ho g hg (A-B)).1 hAB
  have hδ := ((nativeHodgeLaplacian_two_eq_zero_iff b ho g hg (A-B) hs).1 hΔ).2
  have hz := nativeCompact_exact_coclosed_eq_zero (k := 1) (l := 2)
    b ho (rfl : 1+(2+1)=4) g hg (A-B) η hs hη hEq hδ
  exact sub_eq_zero.mp hz

end HarmonicUniqueness

end CannasHarness.Smooth.Ch17NativeCompactStokes

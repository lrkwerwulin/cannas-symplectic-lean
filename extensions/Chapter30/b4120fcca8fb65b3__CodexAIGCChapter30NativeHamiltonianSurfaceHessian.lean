import CannasHarness.CodexAIGCChapter30NativeFreeSurfaceMomentArea

/-! The actual chart derivative and Hessian of the Hamiltonian of a
circle surface at a fixed point. No assumption about two fixed points. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology InnerProductSpace
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

local notation "H" => Model 1

private def surfaceModelBasis : Basis (Fin 2) ℝ H :=
  indexedWeightedModelBasis (weightedShellIndex 0)

private theorem surfaceModelBasis_coord (i j : Fin 2) :
    coord 0 i (surfaceModelBasis j) = if i = j then 1 else 0 := by
  have he : (weightedShellIndex 0).symm j = (0,j) :=
    (Equiv.symm_apply_eq _).2 (by fin_cases j <;> decide)
  rw [surfaceModelBasis,indexedWeightedModelBasis,Basis.reindex_apply,he]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply,coord_apply]

private theorem surface_alt_eval (B : NativeAlt H 2) (u v : H) :
    B ![u,v] = B surfaceModelBasis *
      (u (0,0) * v (0,1) - u (0,1) * v (0,0)) := by
  have hb : blockArea (0 : Fin 1) surfaceModelBasis = 1 := by
    have he : (![surfaceModelBasis 0,surfaceModelBasis 1] : Fin 2 → H) = surfaceModelBasis := by
      funext i
      fin_cases i <;> rfl
    rw [← he,blockArea,covectorVolume_two_eval]
    simp [surfaceModelBasis_coord]
  have hB := DFunLike.congr_fun (B.toAlternatingMap.eq_smul_basis_det surfaceModelBasis) ![u,v]
  have hA := DFunLike.congr_fun ((blockArea (0 : Fin 1)).toAlternatingMap.eq_smul_basis_det
    surfaceModelBasis) ![u,v]
  change B ![u,v] = B surfaceModelBasis * surfaceModelBasis.det ![u,v] at hB
  change blockArea (0 : Fin 1) ![u,v] =
    blockArea (0 : Fin 1) surfaceModelBasis * surfaceModelBasis.det ![u,v] at hA
  rw [hb,one_mul,blockArea,covectorVolume_two_eval,coord_apply,coord_apply,
    coord_apply,coord_apply] at hA
  rw [hB,← hA]
  ring

private theorem surfaceInner_coordinates (z v : H) :
    ⟪z,v⟫_ℝ = z (0,0) * v (0,0) + z (0,1) * v (0,1) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M} {p : M} {b₀ : Basis (Fin 1 × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

def surfaceAreaCoefficient (Ω : Form E M 2) (z : H) : ℝ :=
  Form.pullback (E := H) C.chart.symm Ω z surfaceModelBasis

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem surface_chart_derivative_leftInverse {z : H} (hz : z ∈ C.chart.target) :
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) C.chart.symm z : H →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) C.chart (C.chart.symm z)) =
      ContinuousLinearMap.id ℝ E := by
  let x := C.chart.symm z
  have hx : x ∈ C.chart.source := C.chart.map_target hz
  have hnear : C.chart.symm ∘ C.chart =ᶠ[𝓝 x] (id : M → M) := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    exact C.chart.left_inv hy
  have hC := ((C.smooth x hx).contMDiffAt (C.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD := ((C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hr := mfderiv_comp_of_eq hD hC (C.chart.right_inv hz)
  have hh := hr.symm.trans ((hnear.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))).trans mfderiv_id)
  change (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) C.chart.symm (C.chart (C.chart.symm z)) : H →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) C.chart (C.chart.symm z)) =
      ContinuousLinearMap.id ℝ E at hh
  rwa [C.chart.right_inv hz] at hh

/-- The actual pulled-back Hamiltonian differential is the weighted
radial covector, in the genuine local equivariant chart. -/
theorem surfaceHamiltonian_fderiv (Ω : Form E M 2) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (hm : NativeCircleHamiltonianEquation a Ω μ)
    {z : H} (hz : z ∈ C.chart.target) :
    fderiv ℝ (μ ∘ C.chart.symm) z =
      (-((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω z) • innerSL ℝ z := by
  let D : H →L[ℝ] E := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) C.chart.symm z
  let A : E →L[ℝ] H := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) C.chart (C.chart.symm z)
  let x := C.chart.symm z
  have hD := (C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)
  have hd := mfderiv_comp z ((hμ x).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hzA : A (a.generator x) = velocity C.weights z := by
    have h := C.generator_transport (C.chart.map_target hz)
    rwa [C.chart.right_inv hz] at h
  have he : D (velocity C.weights z) = a.generator x := by
    rw [← hzA]
    exact DFunLike.congr_fun (C.surface_chart_derivative_leftInverse hz) (a.generator x)
  ext v
  have hv := DFunLike.congr_fun hd v
  change fderiv ℝ (μ ∘ C.chart.symm) z v = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ x : E →L[ℝ] ℝ) (D v) at hv
  rw [← nativeFunctionForm_derivative_eval μ hμ x,hm,nativeInsertion_two_eval,← he] at hv
  let B : NativeAlt H 2 := Form.pullback (E := H) C.chart.symm Ω z
  have hvec : (fun i => D (![velocity C.weights z,v] i)) =
      ![D (velocity C.weights z),D v] := by
    funext i
    fin_cases i <;> rfl
  have hB : B ![velocity C.weights z,v] = Form.eval₂ Ω x (D (velocity C.weights z)) (D v) := by
    change Ω x (fun i => D (![velocity C.weights z,v] i)) = _
    rw [hvec]
    rfl
  rw [hv,← hB,surface_alt_eval,velocity_x,velocity_y]
  change B surfaceModelBasis * _ = (-((C.weights 0 : ℤ) : ℝ) * B surfaceModelBasis) * ⟪z,v⟫_ℝ
  rw [surfaceInner_coordinates]
  ring

/-- The coefficient is that of the actual pulled-back form and
smooth on the whole weighted coordinate domain. -/
theorem surfaceAreaCoefficient_smooth (Ω : Form E M 2) (hΩ : Ω.IsSmooth) :
    ContDiffOn ℝ ∞ (C.surfaceAreaCoefficient Ω) C.chart.target :=
  (ContinuousAlternatingMap.apply ℝ H ℝ surfaceModelBasis).contDiff.comp_contDiffOn
    (C.pullbackCoefficients_contDiffOn Ω hΩ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Pullback through the genuine inverse chart preserves nondegeneracy.
In dimension two this says that the literal area coefficient never vanishes. -/
theorem surfaceAreaCoefficient_ne_zero (Ω : Form E M 2) (hΩ : Ω.IsNondegenerate)
    {z : H} (hz : z ∈ C.chart.target) :
    C.surfaceAreaCoefficient Ω z ≠ 0 := by
  intro h0
  let x := C.chart.symm z
  let D : H →L[ℝ] E := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) C.chart.symm z
  let A : E →L[ℝ] H := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) C.chart x
  let e := surfaceModelBasis 0
  have hD : D e = 0 := by
    apply hΩ x (D e)
    intro v
    let B : NativeAlt H 2 := Form.pullback (E := H) C.chart.symm Ω z
    have hv : D (A v) = v :=
      DFunLike.congr_fun (C.surface_chart_derivative_leftInverse hz) v
    have hvv : (fun i => D (![e,A v] i)) = ![D e,v] := by
      funext i
      fin_cases i
      · rfl
      · exact hv
    have h := surface_alt_eval B e (A v)
    change B ![e,A v] = C.surfaceAreaCoefficient Ω z * _ at h
    rw [h0,zero_mul] at h
    change Ω x (fun i => D (![e,A v] i)) = 0 at h
    rwa [hvv] at h
  have he : A (D e) = e := DFunLike.congr_fun (C.chart_derivative_rightInverse hz) e
  rw [hD,_root_.map_zero] at he
  exact surfaceModelBasis.ne_zero 0 he.symm

/-- The genuine second Fréchet derivative at the center is a signed
nonzero scalar multiple of the Euclidean metric for a symplectic form. -/
theorem surfaceHamiltonian_hasFDerivAt_fderiv (Ω : Form E M 2) (hΩ : Ω.IsSmooth)
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hm : NativeCircleHamiltonianEquation a Ω μ) :
    HasFDerivAt (fderiv ℝ (μ ∘ C.chart.symm))
      ((-((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω 0) •
        (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)) (0 : H) := by
  let k : H → ℝ := fun z => -((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω z
  have hc : ContDiffAt ℝ ∞ (C.surfaceAreaCoefficient Ω) (0 : H) :=
    ((C.surfaceAreaCoefficient_smooth Ω hΩ) 0 C.zero_mem_target).contDiffAt
      (C.chart.open_target.mem_nhds C.zero_mem_target)
  have hcd : DifferentiableAt ℝ (C.surfaceAreaCoefficient Ω) (0 : H) :=
    hc.differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (0 : H) := (differentiableAt_const _).mul hcd
  let J : H →L[ℝ] (H →L[ℝ] ℝ) := innerSL ℝ
  have h := hk.hasFDerivAt.smul J.hasFDerivAt
  have h' : HasFDerivAt (fun z => k z • J z) (k 0 • J) (0 : H) := by
    change HasFDerivAt (fun z => k z • J z)
      (k 0 • J + (fderiv ℝ k 0).smulRight (J 0)) (0 : H) at h
    rwa [_root_.map_zero,ContinuousLinearMap.smulRight_zero,add_zero] at h
  apply h'.congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds C.zero_mem_target] with z hz
  exact C.surfaceHamiltonian_fderiv Ω μ hμ hm hz

/-- Strict local inequality with the actual scalar sign of the chart
Hessian. A positive sign applied to the moment yields a strict
local minimum by radial monotonicity on a ball. -/
theorem surfaceHamiltonian_eventually_strict (Ω : Form E M 2) (hΩ : Ω.IsSmooth)
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hm : NativeCircleHamiltonianEquation a Ω μ) (s : ℝ)
    (hs : 0 < s * (-((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω 0)) :
    ∀ᶠ x in 𝓝 p, x ≠ p → s * μ p < s * μ x := by
  let k : H → ℝ := fun z => -((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω z
  have ht₀ := C.chart.open_target.mem_nhds C.zero_mem_target
  have hc₀ : ContinuousAt (fun z => s * k z) 0 :=
    continuousAt_const.mul (continuousAt_const.mul
      (((C.surfaceAreaCoefficient_smooth Ω hΩ) 0 C.zero_mem_target).contDiffAt ht₀).continuousAt)
  have hk₀ : {z | 0 < s * k z} ∈ 𝓝 (0 : H) :=
    hc₀.preimage_mem_nhds (isOpen_Ioi.mem_nhds hs)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht₀ hk₀)
  have hC := ((C.smooth p C.center_mem).contMDiffAt
    (C.chart.open_source.mem_nhds C.center_mem)).continuousAt
  have hball : ∀ᶠ x in 𝓝 p, C.chart x ∈ Metric.ball 0 r :=
    hC.preimage_mem_nhds (by rw [C.center_zero]; exact Metric.ball_mem_nhds _ hr)
  filter_upwards [C.chart.open_source.mem_nhds C.center_mem,hball] with x hx hxr hxp
  let z := C.chart x
  have hz : z ≠ 0 := by
    intro he
    exact hxp (C.chart.injOn hx C.center_mem (he.trans C.center_zero.symm))
  let f : H → ℝ := μ ∘ C.chart.symm
  let F : ℝ → ℝ := fun t => s * f (t • z)
  have htz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ Metric.ball 0 r := by
    have hn : ‖z‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hxr
    change dist (t • z) 0 < r
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hn
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F ((s * k (t • z)) * t * ‖z‖^2) t := by
    have hz' := (hrsub (htz t ht)).1
    have hI := ((C.smooth_inv (t • z) hz').contMDiffAt
      (C.chart.open_target.mem_nhds hz'))
    have hf : DifferentiableAt ℝ f (t • z) :=
      (((hμ (C.chart.symm (t • z))).comp (t • z) hI).contDiffAt).differentiableAt (by simp)
    have hL : HasDerivAt (fun r : ℝ => r • z) z t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const z
    have HL := HasDerivAt.const_mul s (hf.hasFDerivAt.comp_hasDerivAt t hL)
    change HasDerivAt F (s * (fderiv ℝ f (t • z)) z) t at HL
    convert HL using 1
    rw [show fderiv ℝ f (t • z) = k (t • z) • innerSL ℝ (t • z) from
      C.surfaceHamiltonian_fderiv Ω μ hμ hm hz']
    simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  have hmon : StrictMonoOn F (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      rw [(hd t ht').deriv]
      exact mul_pos (mul_pos (hrsub (htz t ht')).2 ht.1) (pow_pos (norm_pos_iff.mpr hz) _)
  have HF := hmon (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) < 1)
  change s * μ (C.chart.symm ((0 : ℝ) • z)) < s * μ (C.chart.symm ((1 : ℝ) • z)) at HF
  rw [zero_smul,one_smul,← C.center_zero,C.chart.left_inv C.center_mem,
    show z = C.chart x from rfl,C.chart.left_inv hx] at HF
  exact HF

/-- With the actual symplectic orientation in the chosen chart,
positive weight is a strict local maximum for the convention
dμ = contraction of Ω with the radian generator. -/
theorem surfaceHamiltonian_positiveWeight_strictMax (Ω : Form E M 2) (hΩ : Ω.IsSmooth)
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hm : NativeCircleHamiltonianEquation a Ω μ)
    (hc : 0 < C.surfaceAreaCoefficient Ω 0) (hw : 0 < C.weights 0) :
    ∀ᶠ x in 𝓝 p, x ≠ p → μ x < μ p := by
  have hwr : (0 : ℝ) < ((C.weights 0 : ℤ) : ℝ) := by exact_mod_cast hw
  have h := C.surfaceHamiltonian_eventually_strict Ω hΩ μ hμ hm (-1) (by nlinarith [mul_pos hwr hc])
  filter_upwards [h] with x hx hxp
  linarith [hx hxp]

/-- In the same orientation and sign convention, negative weight
is a strict local minimum. -/
theorem surfaceHamiltonian_negativeWeight_strictMin (Ω : Form E M 2) (hΩ : Ω.IsSmooth)
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hm : NativeCircleHamiltonianEquation a Ω μ)
    (hc : 0 < C.surfaceAreaCoefficient Ω 0) (hw : C.weights 0 < 0) :
    ∀ᶠ x in 𝓝 p, x ≠ p → μ p < μ x := by
  have hwr : ((C.weights 0 : ℤ) : ℝ) < 0 := by exact_mod_cast hw
  simpa only [one_mul] using C.surfaceHamiltonian_eventually_strict Ω hΩ μ hμ hm 1
    (by simpa only [one_mul] using mul_pos (neg_pos.mpr hwr) hc)

include C in
/-- Every actual isolated fixed point of a Hamiltonian symplectic
surface is a strict local extremum. No orientation assumption or
global cardinality assumption is used for this dichotomy. -/
theorem surfaceHamiltonian_strictExtremum (Ω : Form E M 2) (hΩ : Ω.IsSmooth)
    (hn : Ω.IsNondegenerate) (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hm : NativeCircleHamiltonianEquation a Ω μ) :
    (∀ᶠ x in 𝓝 p, x ≠ p → μ p < μ x) ∨ (∀ᶠ x in 𝓝 p, x ≠ p → μ x < μ p) := by
  have hw : ((C.weights 0 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast C.nonzero_weights 0
  have hc := C.surfaceAreaCoefficient_ne_zero Ω hn C.zero_mem_target
  have h : -((C.weights 0 : ℤ) : ℝ) * C.surfaceAreaCoefficient Ω 0 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hw) hc
  rcases lt_or_gt_of_ne h with hneg | hpos
  · right
    have hh := C.surfaceHamiltonian_eventually_strict Ω hΩ μ hμ hm (-1) (by linarith)
    filter_upwards [hh] with x hx hxp
    linarith [hx hxp]
  · left
    simpa only [one_mul] using C.surfaceHamiltonian_eventually_strict Ω hΩ μ hμ hm 1
      (by simpa only [one_mul] using hpos)

/-- The true sign of the chart coefficient agrees with that of the
ordinary native atlas at the fixed point, because the actual Jacobian
of this chart transition is strictly positive. -/
theorem surfaceAreaCoefficient_positive_iff (Ω : Form E M 2) :
    0 < C.surfaceAreaCoefficient Ω 0 ↔
      0 < topFormCoefficient (b₀.reindex (weightedShellIndex 0)) Ω p ((chartAt E p) p) := by
  let b := b₀.reindex (weightedShellIndex 0)
  let e := chartAt E p
  let d := C.decodedChart
  have hD : C.chart.source ⊆ d.source := by
    change C.chart.source ⊆ C.decodedChart.source
    rw [C.decodedChart_source]
  have hy : e p ∈ (oldToPartialChart p d).source :=
    oldToPartialChart_image_subset p d C.old_source hD ⟨p,C.center_mem,rfl⟩
  have hP : 0 < (fderiv ℝ (oldToPartialChart p d) (e p)).det :=
    C.positive_transition p C.center_mem
  have hQ := partialChartTopCoefficient_overlap_abs b Ω p d C.decodedChart_smooth
    C.decodedChart_smooth_inv hy hP
  have hZ : oldToPartialChart p d (e p) = nativeWeightedReference b₀ 0 := by
    change nativeWeightedReference b₀ (C.chart (e.symm (e p))) = _
    rw [e.left_inv (mem_chart_source E p),C.center_zero]
  rw [abs_of_pos hP,smul_eq_mul,hZ,
    C.weightedChartCoefficient_decode (weightedShellIndex 0) Ω C.zero_mem_target] at hQ
  change (fderiv ℝ (oldToPartialChart p d) (e p)).det *
      C.surfaceAreaCoefficient Ω 0 = topFormCoefficient b Ω p (e p) at hQ
  change 0 < C.surfaceAreaCoefficient Ω 0 ↔ 0 < topFormCoefficient b Ω p (e p)
  rw [← hQ]
  exact ⟨mul_pos hP,fun h => pos_of_mul_pos_right h hP.le⟩

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

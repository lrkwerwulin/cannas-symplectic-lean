import CannasHarness.CodexAIGCChapter17NativeKahlerHarmonicOne
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! Degree-one finiteness without a new elliptic theorem. Use the real
Poincaré lemma on a finite refinement by chart balls, compare potentials
on the union of each overlapping pair, and apply the native compact
Stokes exact/coclosed uniqueness theorem to the glued primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology Uniformity Interval

namespace CannasHarness.Smooth.Ch17NativeHarmonicOneFinite
open Ch17FlatTwoGaffney Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17NativeFiniteCover Ch17NativeCompactStokes Ch17KahlerSurfaceAlgebra
  Ch17HodgeStar Ch17ManifoldHodgeLaplacian Ch17TopFormLinearity
  Ch17EuclideanStokes Ch17HarmonicCharacterization Ch30CartanPrincipal

section Balls
variable (M : Type*) [TopologicalSpace M] [ChartedSpace K M]

/-- A genuine open coordinate ball wholly inside the target chart. -/
structure NativeOneChartBall where
  center : M
  radius : ℝ
  radius_pos : 0 < radius
  within_target : Metric.ball (chartAt K center center) radius ⊆ (chartAt K center).target

namespace NativeOneChartBall
variable {M}

def ball (P : NativeOneChartBall M) : Set K :=
  Metric.ball (chartAt K P.center P.center) P.radius

def region (P : NativeOneChartBall M) : Set M :=
  (chartAt K P.center).symm '' P.ball

theorem isOpen_region (P : NativeOneChartBall M) : IsOpen P.region :=
  (chartAt K P.center).symm.isOpen_image_of_subset_source Metric.isOpen_ball P.within_target

theorem center_mem_region (P : NativeOneChartBall M) : P.center ∈ P.region :=
  ⟨chartAt K P.center P.center, Metric.mem_ball_self P.radius_pos,
    (chartAt K P.center).left_inv (mem_chart_source K P.center)⟩

theorem source_mem_of_region (P : NativeOneChartBall M) {p : M} (hp : p ∈ P.region) :
    p ∈ (chartAt K P.center).source := by
  obtain ⟨y, hy, rfl⟩ := hp
  exact (chartAt K P.center).map_target (P.within_target hy)

theorem chart_mem_ball (P : NativeOneChartBall M) {p : M} (hp : p ∈ P.region) :
    chartAt K P.center p ∈ P.ball := by
  obtain ⟨y, hy, rfl⟩ := hp
  rw [(chartAt K P.center).right_inv (P.within_target hy)]
  exact hy

theorem exists_subset_nhds (p : M) {S : Set M} (hS : S ∈ 𝓝 p) :
    ∃ P : NativeOneChartBall M, P.center = p ∧ P.region ⊆ S := by
  let e := chartAt K p
  have h₀ : p ∈ e.source := mem_chart_source K p
  have h₁ : p ∈ interior S := mem_interior_iff_mem_nhds.mpr hS
  have ho : IsOpen (e '' (e.source ∩ interior S)) := e.isOpen_image_source_inter isOpen_interior
  obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp ho (e p) ⟨p,⟨h₀,h₁⟩,rfl⟩
  have htarget : Metric.ball (e p) r ⊆ e.target := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hR hy
    exact e.map_source hq.1
  refine ⟨⟨p,r,hr,htarget⟩,rfl,?_⟩
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hR hy
  rw [e.left_inv hx.1]
  exact interior_subset hx.2

end NativeOneChartBall

variable {M} [T2Space M] [CompactSpace M]

/-- Fine finite chart-ball cover with a genuine single convex coordinate
ball containing every intersecting pair. No connected-overlap assumption
is needed. Compact uniformity supplies the requisite Lebesgue number. -/
theorem exists_nativeOne_finite_ball_cover :
    ∃ s : Finset M, ∃ P : (↥s) → NativeOneChartBall M,
      (∀ x : M, ∃ i, x ∈ (P i).region) ∧
      ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
        ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region := by
  classical
  letI : UniformSpace M := uniformSpaceOfCompactR1
  have hc : (univ : Set M) ⊆ ⋃ p : NativeOneChartBall M, p.region := by
    intro x _
    obtain ⟨P,hP,-⟩ := NativeOneChartBall.exists_subset_nhds x (Filter.univ_mem : univ ∈ 𝓝 x)
    exact mem_iUnion.mpr ⟨P, hP ▸ P.center_mem_region⟩
  obtain ⟨U,hU,hLeb⟩ := lebesgue_number_lemma isCompact_univ
    (fun P : NativeOneChartBall M => P.isOpen_region) hc
  obtain ⟨V,hV,hSym,hComp⟩ := comp_comp_symm_mem_uniformity_sets hU
  have hsmall (x : M) : ∃ P : NativeOneChartBall M, P.center=x ∧
      P.region ⊆ UniformSpace.ball x V :=
    NativeOneChartBall.exists_subset_nhds x (UniformSpace.ball_mem_nhds x hV)
  choose A hAx hAV using hsmall
  have hxA (x : M) : x ∈ (A x).region := by simpa only [hAx x] using (A x).center_mem_region
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (A x).region)
    (fun x => (A x).isOpen_region) (fun x _ => mem_iUnion.mpr ⟨x,hxA x⟩)
  refine ⟨t,fun i => A i,fun x => ?_,?_⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,hit⟩,hix⟩
  · intro i j hij
    obtain ⟨z,hzi,hzj⟩ := hij
    obtain ⟨B,hB⟩ := hLeb i (mem_univ _)
    refine ⟨B,fun q hq => hB ?_⟩
    change (i.val,q) ∈ U
    rcases hq with hq|hq
    · exact hComp ⟨i.val,⟨i.val,(isRefl_of_mem_uniformity hV).refl i.val,
        (isRefl_of_mem_uniformity hV).refl i.val⟩,hAV i hq⟩
    · exact hComp ⟨j.val,⟨z,hAV i hzi,hSym.symm j.val z (hAV j hzj)⟩,hAV j hq⟩

end Balls

section Potentials
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

private def ℓ₁ : (K →L[ℝ] ℝ) ≃ₗᵢ[ℝ] AlternatingFiber K 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := K) (F := ℝ) (0 : Fin 1)

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- The real coefficient covector of the literal pullback into a chart. -/
def nativeOneChartCovector (A : Form K M 1) (p : M) (y : K) : K →L[ℝ] ℝ :=
  ℓ₁.symm (Form.inChart A p y)

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
theorem nativeOneChartCovector_eval (A : Form K M 1) (p : M) (y v : K) :
    nativeOneChartCovector A p y v = Form.inChart A p y ![v] := by
  obtain ⟨f,hf⟩ := ℓ₁.surjective (Form.inChart A p y)
  unfold nativeOneChartCovector
  rw [← hf,ℓ₁.symm_apply_apply]
  rfl

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOneChartCovector_smooth (A : Form K M 1) (hA : A.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (nativeOneChartCovector A p) (chartAt K p).target :=
  (hA p).continuousLinearMap_comp ℓ₁.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- A closed smooth real one-form has a symmetric genuine derivative of
its coordinate coefficient covectors on the whole valid chart. -/
theorem nativeClosedOne_chart_fderiv_symmetric (A : Form K M 1) (hA : A.IsSmooth)
    (hc : A.exteriorDerivative = 0) (p : M) (y : K) (hy : y ∈ (chartAt K p).target) (u v : K) :
    fderiv ℝ (nativeOneChartCovector A p) y u v =
      fderiv ℝ (nativeOneChartCovector A p) y v u := by
  let a := Form.inChart A p
  have hs := ((hA p y hy).contDiffAt ((chartAt K p).open_target.mem_nhds hy)).differentiableAt
    (by simp)
  have hd := realExteriorDerivative_inChart A hA p hy
  rw [hc] at hd
  have hzero : extDeriv a y = 0 := by
    have h := hd.symm
    change extDerivWithin a (chartAt K p).target y = Form.inChart 0 p y at h
    unfold extDerivWithin at h
    rw [fderivWithin_of_mem_nhds ((chartAt K p).open_target.mem_nhds hy)] at h
    rw [extDeriv,h]
    apply ContinuousAlternatingMap.ext
    intro _; rfl
  have hp := congrArg (fun B : AlternatingFiber K 2 => B ![u,v]) hzero
  change extDeriv a y ![u,v] = 0 at hp
  rw [extDeriv_apply hs,Fin.sum_univ_two] at hp
  have h0 : (0 : Fin 2).removeNth ![u,v] = (![v] : Fin 1 → K) := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  have h1 : (1 : Fin 2).removeNth ![u,v] = (![u] : Fin 1 → K) := by
    funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
  simp only [h0,h1,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Matrix.cons_val_zero,
    Matrix.cons_val_one,one_smul,neg_one_smul,← sub_eq_add_neg] at hp
  let covF := nativeOneChartCovector A p
  have hω : DifferentiableAt ℝ covF y :=
    (((nativeOneChartCovector_smooth A hA p y hy).contDiffAt
      ((chartAt K p).open_target.mem_nhds hy))).differentiableAt (by simp)
  have hEval (a b : K) :
      fderiv ℝ (fun z => Form.inChart A p z ![b]) y a = fderiv ℝ covF y a b := by
    let L : (K →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
    have hL := (L.hasFDerivAt.comp y hω.hasFDerivAt).fderiv
    have hfun : (fun z => Form.inChart A p z ![b]) = L ∘ covF :=
      funext fun z => (nativeOneChartCovector_eval A p z b).symm
    rw [hfun]
    exact DFunLike.congr_fun hL a
  rw [hEval,hEval] at hp
  exact sub_eq_zero.mp hp

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- The canonical radial-segment primitive of the real coordinate one-form. -/
def nativeOneLocalPrimitive (A : Form K M 1) (P : NativeOneChartBall M) : K → ℝ :=
  fun y => curveIntegral (nativeOneChartCovector A P.center)
    (Path.segment (chartAt K P.center P.center) y)

theorem nativeOneLocalPrimitive_hasFDerivAt (A : Form K M 1) (hA : A.IsSmooth)
    (hc : A.exteriorDerivative = 0) (P : NativeOneChartBall M) (y : K) (hy : y ∈ P.ball) :
    HasFDerivAt (nativeOneLocalPrimitive A P) (nativeOneChartCovector A P.center y) y := by
  let t := (chartAt K P.center).target
  let s := P.ball
  have hs : IsOpen s := Metric.isOpen_ball
  have hω : ContDiffOn ℝ ∞ (nativeOneChartCovector A P.center) s :=
    (nativeOneChartCovector_smooth A hA P.center).mono P.within_target
  have h₁ (z : K) (hz : z ∈ s) :
      HasFDerivWithinAt (nativeOneChartCovector A P.center)
        (fderiv ℝ (nativeOneChartCovector A P.center) z) s z :=
    (((hω z hz).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h₂ (z : K) (hz : z ∈ s) (u v : K) :
      fderiv ℝ (nativeOneChartCovector A P.center) z u v =
        fderiv ℝ (nativeOneChartCovector A P.center) z v u :=
    nativeClosedOne_chart_fderiv_symmetric A hA hc P.center z (P.within_target hz) u v
  exact ((convex_ball _ _).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    h₁ (fun z hz u _ v _ => h₂ z hz u v) (Metric.mem_ball_self P.radius_pos) hy).hasFDerivAt
    (hs.mem_nhds hy)

theorem nativeOneLocalPrimitive_contDiffOn (A : Form K M 1) (hA : A.IsSmooth)
    (hc : A.exteriorDerivative = 0) (P : NativeOneChartBall M) :
    ContDiffOn ℝ ∞ (nativeOneLocalPrimitive A P) P.ball := by
  have ha (y : K) (hy : y ∈ P.ball) := nativeOneLocalPrimitive_hasFDerivAt A hA hc P y hy
  have hdiff : DifferentiableOn ℝ (nativeOneLocalPrimitive A P) P.ball :=
    fun y hy => (ha y hy).differentiableAt.differentiableWithinAt
  have hω : ContDiffOn ℝ ∞ (nativeOneChartCovector A P.center) P.ball :=
    (nativeOneChartCovector_smooth A hA P.center).mono P.within_target
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (nativeOneLocalPrimitive A P) P.ball) P.ball :=
    hω.congr fun y hy => (ha y hy).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn y hy)
  have h := contDiffOn_succ_of_fderivWithin hdiff (fun h => ((by decide : (∞ : ℕ∞ω) ≠ ω) h).elim) hD
  simpa only [ENat.coe_top_add_one] using h

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOneLocalPrimitive_integrable (A : Form K M 1) (hA : A.IsSmooth)
    (P : NativeOneChartBall M) (y : K) (hy : y ∈ P.ball) :
    CurveIntegrable (nativeOneChartCovector A P.center)
      (Path.segment (chartAt K P.center P.center) y) := by
  let a := chartAt K P.center P.center
  rw [curveIntegrable_segment]
  apply ContinuousOn.intervalIntegrable
  have hc : ContinuousOn (nativeOneChartCovector A P.center) P.ball :=
    ((nativeOneChartCovector_smooth A hA P.center).mono P.within_target).continuousOn
  have hm : MapsTo (AffineMap.lineMap a y) (uIcc (0:ℝ) 1) P.ball := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (convex_ball _ _).segment_subset (Metric.mem_ball_self P.radius_pos) hy
      (lineMap_mem_segment ℝ a y ht)
  exact (hc.comp (by fun_prop) hm).clm_apply continuousOn_const

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
theorem nativeOneLocalPrimitive_add (A B : Form K M 1) (hA : A.IsSmooth) (hB : B.IsSmooth)
    (P : NativeOneChartBall M) (y : K) (hy : y ∈ P.ball) :
    nativeOneLocalPrimitive (A+B) P y = nativeOneLocalPrimitive A P y + nativeOneLocalPrimitive B P y := by
  have h : nativeOneChartCovector (A+B) P.center =
      nativeOneChartCovector A P.center + nativeOneChartCovector B P.center := by
    funext z; ext v
    simp only [Pi.add_apply,add_apply,nativeOneChartCovector_eval]
    rfl
  unfold nativeOneLocalPrimitive
  rw [h,curveIntegral_add (nativeOneLocalPrimitive_integrable A hA P y hy)
    (nativeOneLocalPrimitive_integrable B hB P y hy)]

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
theorem nativeOneLocalPrimitive_smul (r : ℝ) (A : Form K M 1) (P : NativeOneChartBall M) (y : K) :
    nativeOneLocalPrimitive (r • A) P y = r • nativeOneLocalPrimitive A P y := by
  have h : nativeOneChartCovector (r • A) P.center =
      r • nativeOneChartCovector A P.center := by
    funext z; ext v
    simp only [Pi.smul_apply,smul_apply,nativeOneChartCovector_eval]
    rfl
  unfold nativeOneLocalPrimitive
  rw [h,curveIntegral_smul]

end Potentials

section LocalOnManifold
open Ch15ChartNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

private theorem chart_fwd_smooth (p : M) (x : M) (hx : x ∈ (chartAt K p).source) :
    ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx

private theorem chart_inv_smooth (p : M) (y : K) (hy : y ∈ (chartAt K p).target) :
    ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p).symm y :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
def nativeOnePrimitiveOnManifold (A : Form K M 1) (P : NativeOneChartBall M) : M → ℝ :=
  fun q => nativeOneLocalPrimitive A P (chartAt K P.center q)

/-- The actual local manifold primitives used for gluing. -/
def NativeOnePrimitiveOn (A : Form K M 1) (U : Set M) (f : M → ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f U ∧
    ∀ x ∈ U, ∀ v : K, (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f x) v = A x ![v]

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
theorem NativeOnePrimitiveOn.mono {A : Form K M 1} {U V : Set M} {f : M → ℝ}
    (h : NativeOnePrimitiveOn A V f) (hUV : U ⊆ V) : NativeOnePrimitiveOn A U f :=
  ⟨h.1.mono hUV, fun x hx => h.2 x (hUV hx)⟩

/-- The radial integral of a smooth closed one-form is a genuine smooth
local primitive on the corresponding region of the manifold. -/
theorem nativeOnePrimitiveOnManifold_spec (A : Form K M 1) (hA : A.IsSmooth)
    (hc : A.exteriorDerivative = 0) (P : NativeOneChartBall M) :
    NativeOnePrimitiveOn A P.region (nativeOnePrimitiveOnManifold A P) := by
  let e := chartAt K P.center
  let f := nativeOneLocalPrimitive A P
  have hf : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f P.ball :=
    contMDiffOn_iff_contDiffOn.mpr (nativeOneLocalPrimitive_contDiffOn A hA hc P)
  have he : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ e P.region :=
    fun x hx => (chart_fwd_smooth P.center x (P.source_mem_of_region hx)).contMDiffWithinAt
  refine ⟨hf.comp he (fun _ hx => P.chart_mem_ball hx),?_⟩
  intro x hx v
  have hxs : x ∈ e.source := P.source_mem_of_region hx
  have hy := P.chart_mem_ball hx
  have h := (nativeOneLocalPrimitive_hasFDerivAt A hA hc P (e x) hy).fderiv
  change (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) (f ∘ e) x) v = _
  rw [mfderiv_comp x (((hf _ hy).contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt
      (by simp)) ((chart_fwd_smooth P.center x hxs).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,h]
  let D : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e x
  let U : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e.symm (e x)
  change nativeOneChartCovector A P.center (e x) (D v) = _
  rw [nativeOneChartCovector_eval]
  have hUD : U.comp D = ContinuousLinearMap.id ℝ K := chartInverse_forwardDeriv P.center x hxs
  change A (e.symm (e x)) (fun i => U (![D v] i)) = A x ![v]
  rw [e.left_inv hxs]
  apply congrArg (A x)
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  exact DFunLike.congr_fun hUD v

/-- A genuine chart ball is connected in the exact sense needed for
primitives: two primitives of the same form differ by one constant. -/
theorem nativeOnePrimitive_difference_constant {A : Form K M 1} (P : NativeOneChartBall M)
    {f g : M → ℝ} (hf : NativeOnePrimitiveOn A P.region f)
    (hg : NativeOnePrimitiveOn A P.region g) (x y : M) (hx : x ∈ P.region) (hy : y ∈ P.region) :
    f x - g x = f y - g y := by
  let e := chartAt K P.center
  let φ := f ∘ e.symm
  let ψ := g ∘ e.symm
  have hco (z : K) (hz : z ∈ P.ball) : e.symm z ∈ P.region := ⟨z,hz,rfl⟩
  let D (z : K) : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e.symm z
  let G (F : M → ℝ) (q : M) : K →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) F q
  have hF (F : M → ℝ) (hF : NativeOnePrimitiveOn A P.region F)
      (z : K) (hz : z ∈ P.ball) : HasFDerivAt (F ∘ e.symm) ((G F (e.symm z)).comp (D z)) z := by
    have hi := (chart_inv_smooth P.center z (P.within_target hz)).mdifferentiableAt (by simp)
    have hF' := ((hF.1 _ (hco z hz)).contMDiffAt (P.isOpen_region.mem_nhds (hco z hz))).mdifferentiableAt
      (by simp)
    have hD : fderiv ℝ (F ∘ e.symm) z = (G F (e.symm z)).comp (D z) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z hF' hi
    rw [← hD]
    exact (hF'.comp z hi).differentiableAt.hasFDerivAt
  have hDiff : DifferentiableOn ℝ (φ-ψ) P.ball :=
    fun z hz => ((hF f hf z hz).sub (hF g hg z hz)).differentiableAt.differentiableWithinAt
  have hD (z : K) (hz : z ∈ P.ball) : fderivWithin ℝ (φ-ψ) P.ball z = 0 := by
    have hu : UniqueDiffWithinAt ℝ P.ball z := Metric.isOpen_ball.uniqueDiffOn z hz
    have hd := ((hF f hf z hz).sub (hF g hg z hz)).hasFDerivWithinAt.fderivWithin hu
    change fderivWithin ℝ (φ-ψ) P.ball z = _ at hd
    rw [hd]
    have hfg : G f (e.symm z) = G g (e.symm z) := by
      ext v
      exact (hf.2 _ (hco z hz) v).trans (hg.2 _ (hco z hz) v).symm
    rw [hfg,sub_self]
  have h := (convex_ball _ _).is_const_of_fderivWithin_eq_zero hDiff hD
    (P.chart_mem_ball hx) (P.chart_mem_ball hy)
  change f (e.symm (e x)) - g (e.symm (e x)) = f (e.symm (e y)) - g (e.symm (e y)) at h
  rwa [e.left_inv (P.source_mem_of_region hx),e.left_inv (P.source_mem_of_region hy)] at h

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- A smooth real function is the corresponding native zero-form. -/
def nativeOneFunctionZeroForm (f : M → ℝ) : Form K M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ K (Fin 0) (f x)

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOneFunctionZeroForm_inChart (f : M → ℝ) (p : M) :
    Form.inChart (nativeOneFunctionZeroForm f) p =
      fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ K (Fin 0) (f ((chartAt K p).symm y)) := by
  funext y; ext v; rfl

/-- The actual local charts identify the native d of a smooth zero-form
with its ordinary differential, so the glued primitive is genuinely exact. -/
theorem nativeOneFunctionZeroForm_spec (A : Form K M 1) (f : M → ℝ)
    (hf : NativeOnePrimitiveOn A univ f) :
    (nativeOneFunctionZeroForm f).IsSmooth ∧ (nativeOneFunctionZeroForm f).exteriorDerivative = A := by
  have hfs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f := contMDiffOn_univ.mp hf.1
  have hIn (p : M) : ContDiffOn ℝ ∞ (f ∘ (chartAt K p).symm) (chartAt K p).target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hfs.comp_contMDiffOn (fun y hy => (chart_inv_smooth p y hy).contMDiffWithinAt)
  refine ⟨fun p => ?_,?_⟩
  · rw [nativeOneFunctionZeroForm_inChart]
    exact (hIn p).continuousLinearMap_comp
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ K ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  · funext p
    let e := chartAt K p
    let y := e p
    let s := e.target
    let D : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e p
    let U : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) e.symm y
    let F : K →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f p
    have hp : p ∈ e.source := mem_chart_source K p
    have hy : y ∈ s := e.map_source hp
    have hinv : U.comp D = ContinuousLinearMap.id ℝ K := chartInverse_forwardDeriv p p hp
    have hD : fderivWithin ℝ (f ∘ e.symm) s y =
        F.comp U := by
      rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy),← mfderiv_eq_fderiv,
        mfderiv_comp y (hfs.contMDiffAt.mdifferentiableAt (by simp))
        ((chart_inv_smooth p y hy).mdifferentiableAt (by simp)),e.left_inv hp]
      rfl
    change (extDerivWithin (Form.inChart (nativeOneFunctionZeroForm f) p) s y).compContinuousLinearMap D = A p
    rw [nativeOneFunctionZeroForm_inChart,
      extDerivWithin_constOfIsEmpty _ (e.open_target.uniqueDiffOn y hy)]
    change (ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)
      (fderivWithin ℝ (f ∘ e.symm) s y)).compContinuousLinearMap D = A p
    rw [hD]
    ext v
    change F (U (D (v 0))) = A p v
    have hd : U (D (v 0)) = v 0 := DFunLike.congr_fun hinv (v 0)
    rw [hd]
    have hf' : F (v 0) = A p ![v 0] := hf.2 p (mem_univ p) (v 0)
    rw [hf']
    congr 1
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl

end LocalOnManifold

section Glue
variable {M I : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- Only the actual overlapping pairs enter the coordinate jump data. -/
def NativeOneOverlap (P : I → NativeOneChartBall M) :=
  {u : I × I // ((P u.1).region ∩ (P u.2).region).Nonempty}

instance (P : I → NativeOneChartBall M) [Finite I] : Finite (NativeOneOverlap P) :=
  inferInstanceAs (Finite {u : I × I // ((P u.1).region ∩ (P u.2).region).Nonempty})

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private def overlapBase (P : I → NativeOneChartBall M) (u : NativeOneOverlap P) : M :=
  Classical.choose u.property

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem overlapBase_mem (P : I → NativeOneChartBall M) (u : NativeOneOverlap P) :
    overlapBase P u ∈ (P u.val.1).region ∩ (P u.val.2).region := Classical.choose_spec u.property

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- A real coordinate for each overlapping pair, using the actual
path-integral primitives evaluated at a fixed point of the intersection. -/
def nativeOneOverlapJump (P : I → NativeOneChartBall M) (A : Form K M 1)
    (u : NativeOneOverlap P) : ℝ :=
  nativeOnePrimitiveOnManifold A (P u.val.1) (overlapBase P u) -
    nativeOnePrimitiveOnManifold A (P u.val.2) (overlapBase P u)

/-- In the fine cover, a jump sampled at one point of the overlap is the
jump everywhere on the overlap. The larger convex coordinate ball, not a
connectedness claim about the intersection, is the key. -/
theorem nativeOneOverlapJump_eq_on_overlap (P : I → NativeOneChartBall M)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region)
    (A : Form K M 1) (hA : A.IsSmooth) (hc : A.exteriorDerivative = 0)
    (u : NativeOneOverlap P) (x : M) (hx : x ∈ (P u.val.1).region ∩ (P u.val.2).region) :
    nativeOnePrimitiveOnManifold A (P u.val.1) x -
      nativeOnePrimitiveOnManifold A (P u.val.2) x = nativeOneOverlapJump P A u := by
  obtain ⟨B,hB⟩ := hpair _ _ u.property
  have hi := nativeOnePrimitiveOnManifold_spec A hA hc (P u.val.1)
  have hj := nativeOnePrimitiveOnManifold_spec A hA hc (P u.val.2)
  have hF := nativeOnePrimitiveOnManifold_spec A hA hc B
  have h₁ := nativeOnePrimitive_difference_constant (P u.val.1) hi
    (hF.mono (fun _ hx' => hB (Or.inl hx'))) x (overlapBase P u) hx.1 (overlapBase_mem P u).1
  have h₂ := nativeOnePrimitive_difference_constant (P u.val.2) hj
    (hF.mono (fun _ hx' => hB (Or.inr hx'))) x (overlapBase P u) hx.2 (overlapBase_mem P u).2
  unfold nativeOneOverlapJump
  linarith

/-- Zero sampled jumps glue an actual smooth primitive for the
native closed one-form. -/
theorem nativeOne_exists_smooth_primitive_of_jumps_zero (P : I → NativeOneChartBall M)
    (hcover : ∀ x : M, ∃ i, x ∈ (P i).region)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region)
    (A : Form K M 1) (hA : A.IsSmooth) (hc : A.exteriorDerivative = 0)
    (hzero : ∀ u : NativeOneOverlap P, nativeOneOverlapJump P A u = 0) :
    ∃ B : Form K M 0, B.IsSmooth ∧ B.exteriorDerivative = A := by
  classical
  choose idx hidx using hcover
  let f (x : M) := nativeOnePrimitiveOnManifold A (P (idx x)) x
  have hEq (i : I) : EqOn f (nativeOnePrimitiveOnManifold A (P i)) (P i).region := by
    intro x hx
    let u : NativeOneOverlap P := ⟨(idx x,i),⟨x,hidx x,hx⟩⟩
    have hh := nativeOneOverlapJump_eq_on_overlap P hpair A hA hc u x ⟨hidx x,hx⟩
    rw [hzero] at hh
    exact sub_eq_zero.mp hh
  have hg : NativeOnePrimitiveOn A univ f := by
    have hh (x : M) :
        f =ᶠ[𝓝 x] nativeOnePrimitiveOnManifold A (P (idx x)) := by
      filter_upwards [(P (idx x)).isOpen_region.mem_nhds (hidx x)] with y hy
      exact hEq (idx x) hy
    refine ⟨contMDiffOn_univ.mpr (fun x => ?_),fun x _ v => ?_⟩
    · exact (((nativeOnePrimitiveOnManifold_spec A hA hc (P (idx x))).1 x (hidx x)).contMDiffAt
        ((P (idx x)).isOpen_region.mem_nhds (hidx x))).congr_of_eventuallyEq (hh x)
    · rw [(hh x).mfderiv_eq]
      exact (nativeOnePrimitiveOnManifold_spec A hA hc (P (idx x))).2 x (hidx x) v
  exact ⟨nativeOneFunctionZeroForm f,nativeOneFunctionZeroForm_spec A f hg⟩

end Glue

section Harmonic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- The existing variable-metric manifold star as a true real linear
operator in dimension four. -/
def nativeOneAuxStarLinear {k l : ℕ}
    (b : Basis (Fin 4) ℝ K) (h : k+l=4) (g : RiemannianMetric K M) :
    Form K M k →ₗ[ℝ] Form K M l where
  toFun := manifoldHodgeStar b h g
  map_add' A B := by
    funext p
    let c := actualTangentFrameFour b p
    let G : PositiveInnerProduct K := g p
    rw [show manifoldHodgeStar b h g (A+B) p = _ from manifoldHodgeStar_at_actualTangentFrameFour b h g _ p]
    change coordinateHodgeStar c h (gramOfMetric c G) (A p+B p) =
      manifoldHodgeStar b h g A p + manifoldHodgeStar b h g B p
    rw [manifoldHodgeStar_at_actualTangentFrameFour,manifoldHodgeStar_at_actualTangentFrameFour]
    change coordinateHodgeStar c h (gramOfMetric c G) (A p+B p) =
      coordinateHodgeStar c h (gramOfMetric c G) (A p) +
      coordinateHodgeStar c h (gramOfMetric c G) (B p)
    obtain ⟨f,hf,hor⟩ := metric_exists_oriented_orthonormal_basis c G
    rw [coordinateHodgeStar_eq_of_orthonormal_reference c f h G hf hor,
      coordinateHodgeStar_eq_of_orthonormal_reference c f h G hf hor,
      coordinateHodgeStar_eq_of_orthonormal_reference c f h G hf hor]
    exact map_add (starCAM f h) (show AlternatingFiber K k from A p) (show AlternatingFiber K k from B p)
  map_smul' r A := by
    have mapr (p : M) : manifoldHodgeStar b h g (r • A) p = r • manifoldHodgeStar b h g A p := by
      let c := actualTangentFrameFour b p
      let G : PositiveInnerProduct K := g p
      rw [manifoldHodgeStar_at_actualTangentFrameFour,manifoldHodgeStar_at_actualTangentFrameFour]
      change coordinateHodgeStar c h (gramOfMetric c G) (r • A p) =
        r • coordinateHodgeStar c h (gramOfMetric c G) (A p)
      obtain ⟨f,hf,hor⟩ := metric_exists_oriented_orthonormal_basis c G
      rw [coordinateHodgeStar_eq_of_orthonormal_reference c f h G hf hor,
        coordinateHodgeStar_eq_of_orthonormal_reference c f h G hf hor]
      exact map_smul (starCAM f h) r (show AlternatingFiber K k from A p)
    funext p
    exact mapr p

private theorem nativeOneDelta_add (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A B : Form K M 1) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    manifoldMetricCodifferential b (by decide : 1≤4) g (A+B) =
      manifoldMetricCodifferential b (by decide : 1≤4) g A +
      manifoldMetricCodifferential b (by decide : 1≤4) g B := by
  let S := nativeOneAuxStarLinear b (rfl : 1+3=4) g
  let T := nativeOneAuxStarLinear b (rfl : 4+0=4) g
  have hSA : (S A).IsSmooth := manifoldHodgeStar_isSmooth b ho _ g hg A hA
  have hSB : (S B).IsSmooth := manifoldHodgeStar_isSmooth b ho _ g hg B hB
  change ((-1 : ℝ)^9) • T (S (A+B)).exteriorDerivative =
    ((-1 : ℝ)^9) • T (S A).exteriorDerivative + ((-1 : ℝ)^9) • T (S B).exteriorDerivative
  rw [map_add,nativeExteriorDerivative_add _ _ hSA hSB,map_add,smul_add]

private theorem nativeOneDelta_smul (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (r : ℝ) (A : Form K M 1) :
    manifoldMetricCodifferential b (by decide : 1≤4) g (r • A) =
      r • manifoldMetricCodifferential b (by decide : 1≤4) g A := by
  let S := nativeOneAuxStarLinear b (rfl : 1+3=4) g
  let T := nativeOneAuxStarLinear b (rfl : 4+0=4) g
  change ((-1 : ℝ)^9) • T (S (r • A)).exteriorDerivative =
    r • (((-1 : ℝ)^9) • T (S A).exteriorDerivative)
  rw [map_smul,nativeExteriorDerivative_smul,map_smul,smul_comm]

/-- The actual smooth closed and coclosed native one-forms. -/
def nativeHarmonicOneSubmodule (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) : Submodule ℝ (Form K M 1) where
  carrier := {A | A.IsSmooth ∧ A.exteriorDerivative = 0 ∧
    manifoldMetricCodifferential b (by decide : 1≤4) g A = 0}
  zero_mem' := ⟨(smoothFormSubmodule (M := M) (E := K) 1).zero_mem,
    by simpa only [zero_smul] using nativeExteriorDerivative_smul (0:ℝ) (0 : Form K M 1),
    by simpa only [zero_smul] using nativeOneDelta_smul b g (0:ℝ) (0 : Form K M 1)⟩
  add_mem' := by
    rintro A B ⟨hA,hdA,hδA⟩ ⟨hB,hdB,hδB⟩
    exact ⟨(smoothFormSubmodule (M := M) (E := K) 1).add_mem hA hB,
      by rw [nativeExteriorDerivative_add A B hA hB,hdA,hdB,add_zero],
      by rw [nativeOneDelta_add b g ho hg A B hA hB,hδA,hδB,add_zero]⟩
  smul_mem' := by
    rintro r A ⟨hA,hdA,hδA⟩
    exact ⟨(smoothFormSubmodule (M := M) (E := K) 1).smul_mem r hA,
      by rw [nativeExteriorDerivative_smul,hdA,smul_zero],
      by rw [nativeOneDelta_smul,hδA,smul_zero]⟩

theorem mem_nativeHarmonicOneSubmodule (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) (A : Form K M 1) :
    A ∈ nativeHarmonicOneSubmodule b g ho hg ↔ A.IsSmooth ∧ A.exteriorDerivative = 0 ∧
      manifoldMetricCodifferential b (by decide : 1≤4) g A = 0 := Iff.rfl

variable [CompactSpace M] [T2Space M]

/-- Finitely many true primitive jumps separate the actual harmonic
space; compact Stokes removes the exact kernel. No elliptic result is
used in this degree-one finiteness proof. -/
theorem nativeHarmonicOne_finiteDimensional (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    FiniteDimensional ℝ (nativeHarmonicOneSubmodule b g ho hg) := by
  classical
  obtain ⟨s,P,hcover,hpair⟩ := exists_nativeOne_finite_ball_cover (M := M)
  let H := nativeHarmonicOneSubmodule b g ho hg
  letI : Fintype (NativeOneOverlap P) := Fintype.ofFinite _
  let L : H →ₗ[ℝ] (NativeOneOverlap P → ℝ) :=
    { toFun := fun A => nativeOneOverlapJump P A
      map_add' := by
        intro A B
        funext u
        have hA := A.property.1
        have hB := B.property.1
        have hi := (P u.val.1).chart_mem_ball (overlapBase_mem P u).1
        have hj := (P u.val.2).chart_mem_ball (overlapBase_mem P u).2
        change nativeOneOverlapJump P (A.val+B.val) u =
          nativeOneOverlapJump P A.val u + nativeOneOverlapJump P B.val u
        unfold nativeOneOverlapJump nativeOnePrimitiveOnManifold
        rw [nativeOneLocalPrimitive_add _ _ hA hB _ _ hi,
          nativeOneLocalPrimitive_add _ _ hA hB _ _ hj]
        ring
      map_smul' := by
        intro r A
        funext u
        change nativeOneOverlapJump P (r • A.val) u = r * nativeOneOverlapJump P A.val u
        unfold nativeOneOverlapJump nativeOnePrimitiveOnManifold
        rw [nativeOneLocalPrimitive_smul,nativeOneLocalPrimitive_smul]
        simp only [smul_eq_mul]
        ring }
  have hSep (A : H) (hA : L A = 0) : A = 0 := by
    have hz (u : NativeOneOverlap P) : nativeOneOverlapJump P A.val u = 0 :=
      congrFun hA u
    obtain ⟨B,hB,hD⟩ := nativeOne_exists_smooth_primitive_of_jumps_zero
      P hcover hpair A.val A.property.1 A.property.2.1 hz
    have hForm := nativeCompact_exact_coclosed_eq_zero (k := 0) (l := 3)
      b ho (rfl : 0+(3+1)=4) g hg A.val B A.property.1 hB hD A.property.2.2
    apply Subtype.ext
    exact hForm
  have hI : Function.Injective (fun A : H => L A) := by
    intro A B hab
    have hL : L (A-B) = L A - L B := map_sub L A B
    have hAB : L A = L B := hab
    have hz : L (A-B) = 0 := hL.trans (sub_eq_zero.mpr hAB)
    exact sub_eq_zero.mp (hSep (A-B) hz)
  change FiniteDimensional ℝ H
  exact FiniteDimensional.of_injective L hI

end Harmonic

section ActualKernelAndParity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

/-- A real vector subspace identified with the literal smooth Δ₁ kernel
by the actual compact energy characterization. -/
abbrev nativeSmoothLaplaceOneKernel (g : RiemannianMetric K M)
    (ho : PositiveAtlas (l2Frame 3) M) (hg : MetricCoefficientsSmooth (l2Frame 3) g) :=
  nativeHarmonicOneSubmodule (l2Frame 3) g ho hg

theorem mem_nativeSmoothLaplaceOneKernel (g : RiemannianMetric K M)
    (ho : PositiveAtlas (l2Frame 3) M) (hg : MetricCoefficientsSmooth (l2Frame 3) g) (A : Form K M 1) :
    A ∈ nativeSmoothLaplaceOneKernel g ho hg ↔
      A.IsSmooth ∧ manifoldHodgeLaplacian (l2Frame 3) g 1 (by decide) A = 0 := by
  rw [mem_nativeHarmonicOneSubmodule]
  constructor
  · rintro ⟨hA,hc,hδ⟩
    exact ⟨hA,(laplacian_eq_zero_iff_closed_coclosed g ho hg (by decide : 1≤3+1) A hA).2 ⟨hc,hδ⟩⟩
  · rintro ⟨hA,hΔ⟩
    obtain ⟨hc,hδ⟩ := (laplacian_eq_zero_iff_closed_coclosed g ho hg (by decide : 1≤3+1) A hA).1 hΔ
    exact ⟨hA,hc,hδ⟩

/-- The literal smooth degree-one Hodge Laplacian kernel on the compact
oriented real four-manifold is finite-dimensional. -/
theorem nativeSmoothLaplaceOneKernel_finiteDimensional (g : RiemannianMetric K M)
    (ho : PositiveAtlas (l2Frame 3) M) (hg : MetricCoefficientsSmooth (l2Frame 3) g) :
    FiniteDimensional ℝ (nativeSmoothLaplaceOneKernel g ho hg) :=
  nativeHarmonicOne_finiteDimensional _ _ ho hg

private theorem even_finrank_of_square_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (J : Module.End ℝ V) (hJ : ∀ v, J (J v) = -v) :
    Even (Module.finrank ℝ V) := by
  have hsq : J.comp J = (-1 : ℝ) • (LinearMap.id : Module.End ℝ V) := by
    ext v
    change J (J v) = (-1 : ℝ) • v
    rw [hJ,neg_one_smul]
  have h := congrArg LinearMap.det hsq
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one] at h
  by_contra hn
  have hodd := Nat.not_even_iff_odd.mp hn
  rw [hodd.neg_one_pow] at h
  linarith [mul_self_nonneg (LinearMap.det J)]

/-- The actual real vector space of smooth harmonic one-forms on a
compact Kähler surface has even real dimension. This does not identify
it with degree-one de Rham or singular cohomology. -/
theorem nativeKahler_harmonicOne_even_finrank (b : Basis (Fin 4) ℝ K)
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M) :
    Even (Module.finrank ℝ
      (nativeHarmonicOneSubmodule b g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b w g J hg))) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
  let H := nativeHarmonicOneSubmodule b g.metric ha hm
  letI : FiniteDimensional ℝ H := nativeHarmonicOne_finiteDimensional b g.metric ha hm
  let L := kahlerJstarOneLinear J
  let T : Module.End ℝ H :=
    { toFun := fun A => ⟨L A.val,kahler_Jstar_preserves_harmonic_one b w g J hJ hg ho ha
        A.val A.property.1 A.property.2.1 A.property.2.2⟩
      map_add' := fun A B => Subtype.ext (map_add L A.val B.val)
      map_smul' := fun r A => Subtype.ext (map_smul L r A.val) }
  have hT (A : H) : T (T A) = -A := by
    apply Subtype.ext
    change L (L A.val) = -A.val
    exact kahlerJstarOneLinear_square J A.val
  change Even (Module.finrank ℝ H)
  exact even_finrank_of_square_neg (V := H) T hT

end ActualKernelAndParity
end CannasHarness.Smooth.Ch17NativeHarmonicOneFinite

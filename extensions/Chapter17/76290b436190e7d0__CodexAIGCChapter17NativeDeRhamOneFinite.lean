import CannasHarness.CodexAIGCChapter17NativeHarmonicOneFinite
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The genuine first smooth de Rham quotient and its finite-dimensionality.
Primitive jumps descend modulo coboundaries of chartwise constants.
An exact harmonic form is zero by the verified native compact Stokes
theorem, so taking the class of a harmonic form is injective. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

open Set Filter Module MeasureTheory
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch17NativeDeRhamOneFinite
open Ch17FlatTwoGaffney Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17NativeCompactStokes Ch17NativeHarmonicOneFinite Ch17TopFormLinearity
  Ch30CartanPrincipal

private abbrev literalModuleQuotient {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (P : Submodule R V) := V ⧸ P

section AbstractQuotientAlgebra
variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem literalQuotientRel_iff_sub (P : Submodule R V) (a b : V) :
    P.quotientRel a b ↔ a-b ∈ P := Submodule.quotientRel_def P

private def literalQuotEq (P Q : Submodule R V) (heq : P = Q) :
    literalModuleQuotient P ≃ₗ[R] literalModuleQuotient Q := Submodule.quotEquivOfEq P Q heq

end AbstractQuotientAlgebra

section ZeroAndClosed
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- A literal native zero-form is read as a scalar on the empty tuple. -/
def nativeZeroFormFunction (B : Form K M 0) : M → ℝ :=
  fun p => B p (fun i => Fin.elim0 i)

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
theorem nativeOneFunctionZeroForm_nativeZeroFormFunction (B : Form K M 0) :
    nativeOneFunctionZeroForm (nativeZeroFormFunction B) = B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change B p (fun i => Fin.elim0 i) = B p v
  apply congrArg (B p)
  funext i
  exact Fin.elim0 i

/-- Smooth literal zero-forms give genuine smooth real-valued functions. -/
theorem nativeZeroFormFunction_contMDiff (B : Form K M 0) (hB : B.IsSmooth) :
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ (nativeZeroFormFunction B) := by
  intro p
  let e := chartAt K p
  let R (y : K) : ℝ := Form.inChart B p y (fun i => Fin.elim0 i)
  let L : AlternatingFiber K 0 →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ K ℝ (fun i : Fin 0 => Fin.elim0 i)
  have hR : ContDiffOn ℝ ∞ R e.target := (hB p).continuousLinearMap_comp L
  have hp : p ∈ e.source := mem_chart_source K p
  have hy : e p ∈ e.target := e.map_source hp
  have h₁ : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ R (e p) :=
    contMDiffAt_iff_contDiffAt.mpr ((hR _ hy).contDiffAt (e.open_target.mem_nhds hy))
  have h₂ : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ e p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hp
  have heq : nativeZeroFormFunction B =ᶠ[𝓝 p] R ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    change B x _ = B (e.symm (e x)) _
    rw [e.left_inv hx]
    apply congrArg (B x)
    funext i
    exact Fin.elim0 i
  exact (h₁.comp p h₂).congr_of_eventuallyEq heq

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- Scalar differential of an actual real-valued function as a native
one-form, using the manifold derivative on the given real atlas. -/
def nativeOneFunctionDifferential (f : M → ℝ) : Form K M 1 :=
  fun q => ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)
    (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f q)

theorem nativeOneFunctionZeroForm_differential (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f) :
    (nativeOneFunctionZeroForm f).IsSmooth ∧
      (nativeOneFunctionZeroForm f).exteriorDerivative = nativeOneFunctionDifferential f :=
  nativeOneFunctionZeroForm_spec _ f ⟨contMDiffOn_univ.mpr hf, fun _ _ _ => rfl⟩

theorem nativeZeroFormFunction_isPrimitive (B : Form K M 0) (hB : B.IsSmooth) :
    NativeOnePrimitiveOn B.exteriorDerivative univ (nativeZeroFormFunction B) := by
  have hF := nativeZeroFormFunction_contMDiff B hB
  have hd := (nativeOneFunctionZeroForm_differential (nativeZeroFormFunction B) hF).2
  rw [nativeOneFunctionZeroForm_nativeZeroFormFunction] at hd
  refine ⟨contMDiffOn_univ.mpr hF,fun q _ v => ?_⟩
  rw [hd]
  rfl

/-- The native smooth closed real one-forms, without a span relaxation. -/
def nativeClosedOne (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] : Submodule ℝ (Form K M 1) where
  carrier := {A | A.IsSmooth ∧ A.exteriorDerivative = 0}
  zero_mem' := ⟨(smoothFormSubmodule (E := K) (M := M) 1).zero_mem,
    by simpa only [zero_smul] using nativeExteriorDerivative_smul (0:ℝ) (0 : Form K M 1)⟩
  add_mem' := by
    rintro A B ⟨hA,hdA⟩ ⟨hB,hdB⟩
    exact ⟨(smoothFormSubmodule (E := K) (M := M) 1).add_mem hA hB,
      by rw [nativeExteriorDerivative_add A B hA hB,hdA,hdB,add_zero]⟩
  smul_mem' := by
    rintro r A ⟨hA,hdA⟩
    exact ⟨(smoothFormSubmodule (E := K) (M := M) 1).smul_mem r hA,
      by rw [nativeExteriorDerivative_smul,hdA,smul_zero]⟩

theorem mem_nativeClosedOne (A : Form K M 1) :
    A ∈ nativeClosedOne M ↔ A.IsSmooth ∧ A.exteriorDerivative = 0 := Iff.rfl

/-- The literal d of smooth native zero-forms, with codomain the
actual smooth closed one-forms. -/
def nativeDZeroIntoClosed : SmoothForms (E := K) (M := M) 0 →ₗ[ℝ] nativeClosedOne M where
  toFun B := ⟨B.val.exteriorDerivative,realExteriorDerivative_isSmooth B.val B.property,
    nativeExteriorDerivative_squared B.val B.property⟩
  map_add' A B := Subtype.ext (nativeExteriorDerivative_add A.val B.val A.property B.property)
  map_smul' r A := Subtype.ext (nativeExteriorDerivative_smul r A.val)

/-- Actual smooth exact forms inside the closed real one-forms. -/
def nativeExactOneInClosed (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] : Submodule ℝ (nativeClosedOne M) :=
  LinearMap.range (nativeDZeroIntoClosed (M := M))

theorem mem_nativeExactOneInClosed (A : nativeClosedOne M) :
    A ∈ nativeExactOneInClosed M ↔ ∃ B : Form K M 0, B.IsSmooth ∧ B.exteriorDerivative = A.val := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B.val,B.property,congrArg Subtype.val hB⟩
  · rintro ⟨B,hBs,hB⟩
    exact ⟨⟨B,hBs⟩,Subtype.ext hB⟩

/-- Exact means the differential of a genuine smooth function, not
merely membership in an abstract span. -/
theorem mem_nativeExactOneInClosed_iff_function (A : nativeClosedOne M) :
    A ∈ nativeExactOneInClosed M ↔ ∃ f : M → ℝ,
      ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f ∧ nativeOneFunctionDifferential f = A.val := by
  rw [mem_nativeExactOneInClosed]
  constructor
  · rintro ⟨B,hBs,hB⟩
    let f := nativeZeroFormFunction B
    have hFs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f := nativeZeroFormFunction_contMDiff B hBs
    have hd := (nativeOneFunctionZeroForm_differential f hFs).2
    change (nativeOneFunctionZeroForm (nativeZeroFormFunction B)).exteriorDerivative = _ at hd
    rw [nativeOneFunctionZeroForm_nativeZeroFormFunction,hB] at hd
    exact ⟨f,hFs,hd.symm⟩
  · rintro ⟨f,hFs,hF⟩
    obtain ⟨hB,hd⟩ := nativeOneFunctionZeroForm_differential f hFs
    exact ⟨nativeOneFunctionZeroForm f,hB,hd.trans hF⟩

/-- Genuine degree-one real de Rham cohomology on the whole native manifold. -/
abbrev NativeSmoothDeRhamOne (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] :=
  literalModuleQuotient (R := ℝ) (V := ↥(nativeClosedOne M)) (nativeExactOneInClosed M)

/-- Class of a smooth closed native one-form, in the genuine quotient. -/
def nativeDeRhamOneClass : nativeClosedOne M →ₗ[ℝ] NativeSmoothDeRhamOne M where
  toFun A := Quotient.mk'' A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem nativeClosedOne_neg_mem (E : Submodule ℝ (nativeClosedOne M))
    (A : nativeClosedOne M) (h : A ∈ E) : -A ∈ E := by
  have hn : (-1 : ℝ) • A ∈ E := E.smul_mem (-1) h
  have he : (-1 : ℝ) • A = -A := by
    apply Subtype.ext
    funext p
    exact neg_one_smul ℝ (show AlternatingFiber K 1 from A.val p)
  exact he ▸ hn

private theorem nativeClosedRel_sub (E : Submodule ℝ (nativeClosedOne M)) (A B : nativeClosedOne M) :
    E.quotientRel A B ↔ A-B ∈ E := by
  unfold Submodule.quotientRel
  rw [QuotientAddGroup.leftRel_apply]
  constructor
  · intro h
    have hn : -(-A+B) ∈ E := nativeClosedOne_neg_mem E (-A+B) h
    have he : -(-A+B) = A-B := by
      apply Subtype.ext
      change -(-A.val+B.val) = A.val-B.val
      abel
    exact he ▸ hn
  · intro h
    have hn : -(A-B) ∈ E := nativeClosedOne_neg_mem E (A-B) h
    have he : -(A-B) = -A+B := by
      apply Subtype.ext
      change -(A.val-B.val) = -A.val+B.val
      abel
    exact he ▸ hn

theorem nativeDeRhamOneClass_eq_zero_iff (A : nativeClosedOne M) :
    nativeDeRhamOneClass A = 0 ↔ A ∈ nativeExactOneInClosed M := by
  let E := nativeExactOneInClosed M
  change (Quotient.mk'' A : NativeSmoothDeRhamOne M) = Quotient.mk'' (0 : nativeClosedOne M) ↔ A ∈ E
  have h0 : A - (0 : nativeClosedOne M) = A := by
    apply Subtype.ext
    funext p
    exact sub_zero (show AlternatingFiber K 1 from A.val p)
  constructor
  · intro h
    have hh : E.quotientRel A (0 : nativeClosedOne M) := Quotient.exact h
    have hn := (nativeClosedRel_sub E A 0).mp hh
    exact h0 ▸ hn
  · intro h
    have hn : A - (0 : nativeClosedOne M) ∈ E := h0.symm ▸ h
    have hh : E.quotientRel A (0 : nativeClosedOne M) :=
      (nativeClosedRel_sub E A 0).mpr hn
    exact Quotient.sound hh

end ZeroAndClosed

section Periods
variable {M I : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- A chartwise constant cochain has the coboundary cⱼ − cᵢ on each
genuine pair overlap. The sign matches the radial primitive jumps. -/
def nativeOneChartCoboundary (P : I → NativeOneChartBall M) :
    (I → ℝ) →ₗ[ℝ] (NativeOneOverlap P → ℝ) where
  toFun c u := c u.val.2 - c u.val.1
  map_add' c d := by funext u; change (c u.val.2+d u.val.2)-(c u.val.1+d u.val.1) = _; simp; ring
  map_smul' r c := by funext u; change r*c u.val.2-r*c u.val.1 = r*(c u.val.2-c u.val.1); ring

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOnePrimitiveOn_add_constant {A : Form K M 1} {U : Set M} {f : M → ℝ}
    (hU : IsOpen U) (h : NativeOnePrimitiveOn A U f) (c : ℝ) :
    NativeOnePrimitiveOn A U (fun x => f x + c) := by
  refine ⟨h.1.add contMDiffOn_const,?_⟩
  intro x hx v
  let D : K →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f x
  have hd : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f x :=
    ((h.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,ℝ) (fun _ : M => c) x := mdifferentiableAt_const
  let D₀ : K →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) (fun _ : M => c) x
  have hd₀ : D₀ = 0 := mfderiv_const
  have hEq : (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) (fun q => f q + c) x : K →L[ℝ] ℝ) = D := by
    calc
      _ = D + D₀ := mfderiv_add hd hc
      _ = D := by rw [hd₀,add_zero]
  change (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) (fun q => f q+c) x : K →L[ℝ] ℝ) v = _
  rw [hEq]
  exact h.2 x hx v

/-- Smooth manifold primitives that agree on the overlaps glue to an
actual global smooth zero-form primitive. -/
theorem nativeOne_glue_adjusted_primitives
    (U : I → Set M) (hu : ∀ i, IsOpen (U i))
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (A : Form K M 1) (f : I → M → ℝ)
    (hf : ∀ i, NativeOnePrimitiveOn A (U i) (f i))
    (heq : ∀ i j, EqOn (f i) (f j) (U i ∩ U j)) :
    ∃ B : Form K M 0, B.IsSmooth ∧ B.exteriorDerivative = A := by
  classical
  choose idx hidx using hcover
  let F (x : M) := f (idx x) x
  have hEv (x : M) : F =ᶠ[𝓝 x] f (idx x) := by
    filter_upwards [(hu (idx x)).mem_nhds (hidx x)] with y hy
    exact heq (idx y) (idx x) ⟨hidx y,hy⟩
  have hGlobal : NativeOnePrimitiveOn A univ F := by
    refine ⟨contMDiffOn_univ.mpr (fun x => ?_),fun x _ v => ?_⟩
    · exact (((hf (idx x)).1 x (hidx x)).contMDiffAt
        ((hu (idx x)).mem_nhds (hidx x))).congr_of_eventuallyEq (hEv x)
    · rw [(hEv x).mfderiv_eq]
      exact (hf (idx x)).2 x (hidx x) v
  exact ⟨nativeOneFunctionZeroForm F,nativeOneFunctionZeroForm_spec A F hGlobal⟩

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOnePrimitive_center_zero (A : Form K M 1) (P : NativeOneChartBall M) :
    nativeOnePrimitiveOnManifold A P P.center = 0 := by
  unfold nativeOnePrimitiveOnManifold nativeOneLocalPrimitive
  rw [curveIntegral_segment]
  simp

private theorem nativeOnePrimitive_eq_global_sub_center (A : Form K M 1) (hA : A.IsSmooth)
    (hc : A.exteriorDerivative = 0) (f : M → ℝ) (hf : NativeOnePrimitiveOn A univ f)
    (P : NativeOneChartBall M) (x : M) (hx : x ∈ P.region) :
    nativeOnePrimitiveOnManifold A P x = f x - f P.center := by
  have h := nativeOnePrimitive_difference_constant P (nativeOnePrimitiveOnManifold_spec A hA hc P)
    (hf.mono (subset_univ _)) x P.center hx P.center_mem_region
  rw [nativeOnePrimitive_center_zero] at h
  linarith

/-- The finite linear jump map defined by the actual segment primitives. -/
def nativeOneJumpLinear (P : I → NativeOneChartBall M)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region) :
    nativeClosedOne M →ₗ[ℝ] (NativeOneOverlap P → ℝ) where
  toFun A := nativeOneOverlapJump P A.val
  map_add' A B := by
    funext u
    obtain ⟨x,hx⟩ := u.property
    have he (X : nativeClosedOne M) :
        nativeOneOverlapJump P X.val u =
          nativeOnePrimitiveOnManifold X.val (P u.val.1) x -
          nativeOnePrimitiveOnManifold X.val (P u.val.2) x :=
      (nativeOneOverlapJump_eq_on_overlap P hpair X.val X.property.1 X.property.2 u x hx).symm
    change nativeOneOverlapJump P (A+B).val u =
      nativeOneOverlapJump P A.val u + nativeOneOverlapJump P B.val u
    rw [he (A+B),he A,he B]
    unfold nativeOnePrimitiveOnManifold
    change nativeOneLocalPrimitive (A.val+B.val) _ _ - nativeOneLocalPrimitive (A.val+B.val) _ _ = _
    rw [nativeOneLocalPrimitive_add _ _ A.property.1 B.property.1 _ _
        ((P u.val.1).chart_mem_ball hx.1),
      nativeOneLocalPrimitive_add _ _ A.property.1 B.property.1 _ _
        ((P u.val.2).chart_mem_ball hx.2)]
    ring
  map_smul' r A := by
    funext u
    obtain ⟨x,hx⟩ := u.property
    have he (X : nativeClosedOne M) :
        nativeOneOverlapJump P X.val u =
          nativeOnePrimitiveOnManifold X.val (P u.val.1) x -
          nativeOnePrimitiveOnManifold X.val (P u.val.2) x :=
      (nativeOneOverlapJump_eq_on_overlap P hpair X.val X.property.1 X.property.2 u x hx).symm
    change nativeOneOverlapJump P (r • A).val u = r * nativeOneOverlapJump P A.val u
    rw [he (r • A),he A]
    unfold nativeOnePrimitiveOnManifold
    change nativeOneLocalPrimitive (r • A.val) _ _ - nativeOneLocalPrimitive (r • A.val) _ _ = _
    rw [nativeOneLocalPrimitive_smul,nativeOneLocalPrimitive_smul]
    simp only [smul_eq_mul]
    ring

/-- The sole obstruction measured by the overlap jumps modulo constants
is genuine smooth exactness, in both directions. -/
theorem nativeOne_exact_iff_jumps_coboundary (P : I → NativeOneChartBall M)
    (hcover : ∀ x : M, ∃ i, x ∈ (P i).region)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region)
    (A : nativeClosedOne M) :
    A ∈ nativeExactOneInClosed M ↔
      nativeOneJumpLinear P hpair A ∈ LinearMap.range (nativeOneChartCoboundary P) := by
  rw [mem_nativeExactOneInClosed]
  constructor
  · rintro ⟨B,hBs,hB⟩
    let f := nativeZeroFormFunction B
    have hf : NativeOnePrimitiveOn A.val univ f := by
      rw [← hB]
      exact nativeZeroFormFunction_isPrimitive B hBs
    refine ⟨fun i => f (P i).center, ?_⟩
    funext u
    obtain ⟨x,hx⟩ := u.property
    have hj := nativeOneOverlapJump_eq_on_overlap P hpair A.val A.property.1 A.property.2 u x hx
    change f (P u.val.2).center - f (P u.val.1).center = nativeOneOverlapJump P A.val u
    rw [← hj,
      nativeOnePrimitive_eq_global_sub_center _ A.property.1 A.property.2 f hf _ x hx.1,
      nativeOnePrimitive_eq_global_sub_center _ A.property.1 A.property.2 f hf _ x hx.2]
    ring
  · rintro ⟨c,hc⟩
    let F (i : I) (x : M) := nativeOnePrimitiveOnManifold A.val (P i) x + c i
    have hf (i : I) : NativeOnePrimitiveOn A.val (P i).region (F i) :=
      nativeOnePrimitiveOn_add_constant (P i).isOpen_region
        (nativeOnePrimitiveOnManifold_spec _ A.property.1 A.property.2 _) _
    refine nativeOne_glue_adjusted_primitives (fun i => (P i).region)
      (fun i => (P i).isOpen_region) hcover A.val F hf ?_
    intro i j x hx
    let u : NativeOneOverlap P := ⟨(i,j),⟨x,hx⟩⟩
    have h₁ := nativeOneOverlapJump_eq_on_overlap P hpair A.val A.property.1 A.property.2 u x hx
    have h₂ := congrFun hc u
    change c j - c i = nativeOneOverlapJump P A.val u at h₂
    change nativeOnePrimitiveOnManifold A.val (P i) x -
      nativeOnePrimitiveOnManifold A.val (P j) x = nativeOneOverlapJump P A.val u at h₁
    change nativeOnePrimitiveOnManifold A.val (P i) x + c i =
      nativeOnePrimitiveOnManifold A.val (P j) x + c j
    linarith

end Periods

section FiniteQuotient
variable {M I : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- All pair jumps modulo the actual linear subspace of chart-constant
coboundaries. A cocycle condition on triples is not needed for finiteness. -/
abbrev NativeOneJumpQuotient (P : I → NativeOneChartBall M) :=
  (NativeOneOverlap P → ℝ) ⧸ LinearMap.range (nativeOneChartCoboundary P)

set_option maxHeartbeats 220000 in
/-- Passing to the genuine de Rham quotient descends the linear jump
map after quotienting by coboundaries of chartwise constants. -/
def nativeDeRhamOneJumpMap (P : I → NativeOneChartBall M)
    (hcover : ∀ x : M, ∃ i, x ∈ (P i).region)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region) :
    NativeSmoothDeRhamOne M →ₗ[ℝ] NativeOneJumpQuotient P := by
  let C := LinearMap.range (nativeOneChartCoboundary P)
  let E := nativeExactOneInClosed M
  let J := nativeOneJumpLinear P hpair
  let π (x : NativeOneOverlap P → ℝ) : NativeOneJumpQuotient P := Quotient.mk'' x
  have hrel (A B : nativeClosedOne M) (h : E.quotientRel A B) : π (J A) = π (J B) := by
    have hab := (nativeClosedRel_sub E A B).mp h
    have hL : J (A-B) = J A-J B := map_sub J A B
    have hC : J (A-B) ∈ C := (nativeOne_exact_iff_jumps_coboundary P hcover hpair (A-B)).mp hab
    rw [hL] at hC
    have hR : C.quotientRel (J A) (J B) := (literalQuotientRel_iff_sub (R := ℝ) (V := NativeOneOverlap P → ℝ) C (J A) (J B)).mpr hC
    exact Quotient.sound hR
  let F (q : NativeSmoothDeRhamOne M) := Quotient.liftOn q (fun A => π (J A)) hrel
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro q r
    induction q using Quotient.inductionOn with
    | h A =>
      induction r using Quotient.inductionOn with
      | h B =>
        change π (J (A+B)) = π (J A + J B)
        exact congrArg π (map_add J A B)
  · intro c q
    induction q using Quotient.inductionOn with
    | h A =>
      change π (J (c • A)) = π (c • J A)
      exact congrArg π (map_smul J c A)

set_option maxHeartbeats 220000 in
/-- The quotient map by jumps is injective. This uses the proved gluing
of corrected primitives and not an assumed cohomology comparison. -/
theorem nativeDeRhamOneJumpMap_injective (P : I → NativeOneChartBall M)
    (hcover : ∀ x : M, ∃ i, x ∈ (P i).region)
    (hpair : ∀ i j, ((P i).region ∩ (P j).region).Nonempty →
      ∃ B : NativeOneChartBall M, (P i).region ∪ (P j).region ⊆ B.region) :
    Function.Injective (nativeDeRhamOneJumpMap P hcover hpair) := by
  let E := nativeExactOneInClosed M
  let C := LinearMap.range (nativeOneChartCoboundary P)
  let J := nativeOneJumpLinear P hpair
  intro q r h
  induction q using Quotient.inductionOn with
  | h A =>
    induction r using Quotient.inductionOn with
    | h B =>
      change (Quotient.mk'' (J A) : NativeOneJumpQuotient P) = Quotient.mk'' (J B) at h
      have h' : C.quotientRel (J A) (J B) := Quotient.exact h
      have hC : J A-J B ∈ C := (literalQuotientRel_iff_sub (R := ℝ) (V := NativeOneOverlap P → ℝ) C (J A) (J B)).mp h'
      have hL : J (A-B) = J A-J B := map_sub J A B
      rw [← hL] at hC
      have hE := (nativeOne_exact_iff_jumps_coboundary P hcover hpair (A-B)).mpr hC
      have hr : E.quotientRel A B := (nativeClosedRel_sub E A B).mpr hE
      exact Quotient.sound hr

variable [T2Space M] [CompactSpace M]

/-- The real first smooth de Rham cohomology of the compact manifold is
finite-dimensional, independently of any harmonic representative theorem. -/
theorem nativeSmoothDeRhamOne_finiteDimensional :
    FiniteDimensional ℝ (NativeSmoothDeRhamOne M) := by
  classical
  obtain ⟨s,P,hcover,hpair⟩ := exists_nativeOne_finite_ball_cover (M := M)
  letI : Fintype (NativeOneOverlap P) := Fintype.ofFinite _
  exact FiniteDimensional.of_injective (nativeDeRhamOneJumpMap P hcover hpair)
    (nativeDeRhamOneJumpMap_injective P hcover hpair)

end FiniteQuotient

section Harmonic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- Forget coclosedness, retaining the actual smooth closed native one-form. -/
def nativeHarmonicOneClosedInclusion (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    nativeHarmonicOneSubmodule b g ho hg →ₗ[ℝ] nativeClosedOne M where
  toFun A := ⟨A.val,A.property.1,A.property.2.1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Take the genuine de Rham class of a native smooth harmonic one-form. -/
def nativeHarmonicOneClass (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    nativeHarmonicOneSubmodule b g ho hg →ₗ[ℝ] NativeSmoothDeRhamOne M := by
  let Z := nativeHarmonicOneClosedInclusion b g ho hg
  let Q : nativeClosedOne M →ₗ[ℝ] NativeSmoothDeRhamOne M := nativeDeRhamOneClass
  refine { toFun := fun A => Q (Z A), map_add' := ?_, map_smul' := ?_ }
  · intro A B
    exact (congrArg Q (map_add Z A B)).trans (map_add Q (Z A) (Z B))
  · intro r A
    exact (congrArg Q (map_smul Z r A)).trans (map_smul Q r (Z A))

variable [T2Space M] [CompactSpace M]

/-- An exact harmonic one-form is zero by actual compact Stokes.
Consequently the genuine harmonic class map is injective. -/
theorem nativeHarmonicOneClass_injective (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g) :
    Function.Injective (nativeHarmonicOneClass b g ho hg) := by
  let H := nativeHarmonicOneSubmodule b g ho hg
  let L := nativeHarmonicOneClass b g ho hg
  have hz (A : H) (hA : L A = 0) : A = 0 := by
    have hA' : nativeDeRhamOneClass (nativeHarmonicOneClosedInclusion b g ho hg A) = 0 := hA
    have hE := (nativeDeRhamOneClass_eq_zero_iff
      (nativeHarmonicOneClosedInclusion b g ho hg A)).mp hA' 
    obtain ⟨B,hBs,hd⟩ := (mem_nativeExactOneInClosed _).mp hE
    have hr : B.exteriorDerivative = A.val := hd
    apply Subtype.ext
    exact nativeCompact_exact_coclosed_eq_zero (k := 0) (l := 3)
      b ho (rfl : 0+(3+1)=4) g hg A.val B A.property.1 hBs hr A.property.2.2
  intro A B hab
  have hab' : L A = L B := hab
  have hSub : L (A-B) = L A - L B := map_sub L A B
  exact sub_eq_zero.mp (hz (A-B) (hSub.trans (sub_eq_zero.mpr hab')))

end Harmonic


section ProjectComparison
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeOne_smoothOn_univ_iff {k : ℕ} (A : Form K M k) :
    A.IsSmoothOn univ ↔ A.IsSmooth := by
  simp [Form.IsSmoothOn,Form.IsSmooth]

/-- On the whole manifold the old span of smooth closed representatives
equals the genuine closed-form subspace; no extra forms entered it. -/
theorem nativeClosedOne_eq_project_cocycles :
    nativeClosedOne M = deRhamCocycles K M (univ : Set M) 1 := by
  unfold deRhamCocycles
  have hS : {A : Form K M 1 | A.IsSmoothOn univ ∧ ∀ p ∈ (univ : Set M),
      A.exteriorDerivative p = 0} = (nativeClosedOne M : Set (Form K M 1)) := by
    ext A
    simp only [mem_setOf_eq,SetLike.mem_coe,mem_nativeClosedOne,nativeOne_smoothOn_univ_iff,mem_univ,
      forall_const]
    exact and_congr_right fun _ => funext_iff.symm
  rw [hS,Submodule.span_eq]

/-- Exact one-forms as a subspace of all degree-one forms. -/
def nativeExactOneAmbient (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] : Submodule ℝ (Form K M 1) :=
  (nativeExactOneInClosed M).map (nativeClosedOne M).subtype

theorem mem_nativeExactOneAmbient (A : Form K M 1) :
    A ∈ nativeExactOneAmbient M ↔ ∃ B : Form K M 0, B.IsSmooth ∧ B.exteriorDerivative = A := by
  constructor
  · rintro ⟨C,hC,hCA⟩
    obtain ⟨B,hB,hd⟩ := (mem_nativeExactOneInClosed C).mp hC
    exact ⟨B,hB,hd.trans hCA⟩
  · rintro ⟨B,hBs,hd⟩
    let C : nativeClosedOne M := nativeDZeroIntoClosed ⟨B,hBs⟩
    refine ⟨C,?_,hd⟩
    exact ⟨⟨B,hBs⟩,rfl⟩

/-- On the whole manifold the older span of smooth exact forms also
equals the literal image of d on smooth zero-forms. -/
theorem nativeExactOneAmbient_eq_project_boundaries :
    nativeExactOneAmbient M = deRhamBoundaries K M (univ : Set M) 1 := by
  change nativeExactOneAmbient M =
    Submodule.span ℝ {A : Form K M 1 | ∃ B : Form K M 0, B.IsSmoothOn univ ∧
      ∀ p ∈ (univ : Set M), A p = B.exteriorDerivative p}
  have hS : {A : Form K M 1 | ∃ B : Form K M 0, B.IsSmoothOn univ ∧
      ∀ p ∈ (univ : Set M), A p = B.exteriorDerivative p} =
      (nativeExactOneAmbient M : Set (Form K M 1)) := by
    ext A
    simp only [mem_setOf_eq,SetLike.mem_coe,mem_nativeExactOneAmbient,nativeOne_smoothOn_univ_iff,mem_univ,
      forall_const]
    exact exists_congr fun B => and_congr_right fun _ => funext_iff.symm.trans eq_comm
  rw [hS,Submodule.span_eq]

set_option maxHeartbeats 220000 in
/-- The newly verified literal quotient identifies with the project's
pre-existing degree-one global de Rham cohomology. -/
def nativeSmoothDeRhamOne_equiv_project :
    NativeSmoothDeRhamOne M ≃ₗ[ℝ] DeRhamCohomology K M (univ : Set M) 1 := by
  change NativeSmoothDeRhamOne M ≃ₗ[ℝ]
    cohomologyQuotient (deRhamCocycles K M univ 1) (deRhamBoundaries K M univ 1)
  rw [← nativeClosedOne_eq_project_cocycles,← nativeExactOneAmbient_eq_project_boundaries]
  have h : nativeExactOneInClosed M = (nativeExactOneAmbient M).comap (nativeClosedOne M).subtype := by
    ext A
    exact (mem_nativeExactOneInClosed A).trans (mem_nativeExactOneAmbient A.val).symm
  exact literalQuotEq (R := ℝ) (V := ↥(nativeClosedOne M)) _ _ h

variable [T2Space M] [CompactSpace M]

theorem projectDeRhamOne_finiteDimensional :
    FiniteDimensional ℝ (DeRhamCohomology K M (univ : Set M) 1) := by
  letI : FiniteDimensional ℝ (NativeSmoothDeRhamOne M) := nativeSmoothDeRhamOne_finiteDimensional
  exact FiniteDimensional.of_injective (nativeSmoothDeRhamOne_equiv_project (M := M)).symm.toLinearMap
    (nativeSmoothDeRhamOne_equiv_project (M := M)).symm.injective

end ProjectComparison


section PoissonReduction
open Ch17ManifoldHodgeLaplacian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

private theorem nativeOneCodifferential_sub (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A B : Form K M 1) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    manifoldMetricCodifferential b (by decide : 1≤4) g (A-B) =
      manifoldMetricCodifferential b (by decide : 1≤4) g A -
      manifoldMetricCodifferential b (by decide : 1≤4) g B := by
  let S := nativeOneAuxStarLinear b (rfl : 1+3=4) g
  let T := nativeOneAuxStarLinear b (rfl : 4+0=4) g
  let D := smoothExteriorDerivative (E := K) (M := M) (rfl : 3+1=4)
  let α : SmoothForms (E := K) (M := M) 3 :=
    ⟨S A,manifoldHodgeStar_isSmooth b ho _ g hg A hA⟩
  let β : SmoothForms (E := K) (M := M) 3 :=
    ⟨S B,manifoldHodgeStar_isSmooth b ho _ g hg B hB⟩
  have hS : S (A-B) = S A - S B := map_sub S A B
  have hD : (S A-S B).exteriorDerivative = (S A).exteriorDerivative-(S B).exteriorDerivative := by
    have h := congrArg Subtype.val (map_sub D α β)
    exact h
  have hT : T ((S A).exteriorDerivative-(S B).exteriorDerivative) =
      T (S A).exteriorDerivative-T (S B).exteriorDerivative := map_sub T _ _
  change ((-1 : ℝ)^9) • T (S (A-B)).exteriorDerivative =
    ((-1 : ℝ)^9) • T (S A).exteriorDerivative - ((-1 : ℝ)^9) • T (S B).exteriorDerivative
  rw [hS,hD,hT,smul_sub]

/-- A class is represented by a harmonic one-form exactly when its chosen
closed representative can be corrected by a smooth exact one-form to
become coclosed. This equivalence makes no existence assertion. -/
theorem nativeOneClass_in_harmonic_range_iff_coclosed_correction
    (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A : nativeClosedOne M) :
    nativeDeRhamOneClass A ∈ LinearMap.range (nativeHarmonicOneClass b g ho hg) ↔
      ∃ B : SmoothForms (E := K) (M := M) 0,
        manifoldMetricCodifferential b (by decide : 1≤4) g (A.val-B.val.exteriorDerivative) = 0 := by
  let Q : nativeClosedOne M →ₗ[ℝ] NativeSmoothDeRhamOne M := nativeDeRhamOneClass
  constructor
  · rintro ⟨H,hH⟩
    let C := nativeHarmonicOneClosedInclusion b g ho hg H
    have hQ : Q C = Q A := hH
    have hSub : Q (A-C) = Q A - Q C := map_sub Q A C
    have h0 : Q (A-C) = 0 := hSub.trans (sub_eq_zero.mpr hQ.symm)
    have hE := (nativeDeRhamOneClass_eq_zero_iff (A-C)).mp h0
    obtain ⟨B,hBs,hd⟩ := (mem_nativeExactOneInClosed _).mp hE
    change B.exteriorDerivative = A.val-H.val at hd
    refine ⟨⟨B,hBs⟩,?_⟩
    have hDiff : A.val-B.exteriorDerivative = H.val := by rw [hd]; abel
    change manifoldMetricCodifferential b (by decide : 1≤4) g (A.val-B.exteriorDerivative) = 0
    rw [hDiff]
    exact H.property.2.2
  · rintro ⟨B,hB⟩
    let D := nativeDZeroIntoClosed B
    let C : nativeClosedOne M := A-D
    let H : nativeHarmonicOneSubmodule b g ho hg := ⟨C.val,C.property.1,C.property.2,hB⟩
    refine ⟨H,?_⟩
    have hE : D ∈ nativeExactOneInClosed M := ⟨B,rfl⟩
    have hD := (nativeDeRhamOneClass_eq_zero_iff D).mpr hE
    have hT : Q (A-D) = Q A - Q D := map_sub Q A D
    change Q (A-D) = Q A
    change Q D = 0 at hD
    rw [hT,hD,sub_zero]

/-- The precise scalar Poisson equation whose smooth solvability for a
closed representative is equivalent to having a harmonic representative
of that class. No solution or surjectivity is claimed here. -/
theorem nativeOneClass_in_harmonic_range_iff_poisson
    (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A : nativeClosedOne M) :
    nativeDeRhamOneClass A ∈ LinearMap.range (nativeHarmonicOneClass b g ho hg) ↔
      ∃ B : SmoothForms (E := K) (M := M) 0,
        manifoldHodgeLaplacian b g 0 (by decide) B.val =
          manifoldMetricCodifferential b (by decide : 1≤4) g A.val := by
  rw [nativeOneClass_in_harmonic_range_iff_coclosed_correction]
  refine exists_congr (fun B => ?_)
  have hBs : B.val.exteriorDerivative.IsSmooth :=
    realExteriorDerivative_isSmooth B.val B.property
  rw [nativeOneCodifferential_sub b g ho hg _ _ A.property.1 hBs,
    manifoldLaplacian_zero_eq b g (by decide : (1:ℕ)≤4),sub_eq_zero,eq_comm]

end PoissonReduction

end CannasHarness.Smooth.Ch17NativeDeRhamOneFinite

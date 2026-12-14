import CannasHarness.Chapter17ActualKodairaThurstonClosedChartwiseSubmodules
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The actual ordinary derivative on the same atlas, with a linear range
of exact forms consisting precisely of globally smooth primitives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

def ktActualChartwiseDerivative (f : ActualKTQuotient → ℝ) : KTNativeOneForm :=
  fun q => fderiv ℝ (f ∘ (chartAt KTComplex q).symm) (chartAt KTComplex q q)

theorem ktActualChartArgument_is_target (q : ActualKTQuotient) :
    chartAt KTComplex q q ∈ (chartAt KTComplex q).target :=
  (chartAt KTComplex q).map_source (mem_chart_source KTComplex q)

theorem ktChartwiseSmoothFunction_preferred (f : KTChartwiseSmoothFunction) (q : ActualKTQuotient) :
    DifferentiableAt ℝ (f.1 ∘ (chartAt KTComplex q).symm) (chartAt KTComplex q q) := by
  have hc : chartAt KTComplex q ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
  obtain ⟨x,hx⟩ := hc
  have hq : ktComplexChart x q ∈ (ktComplexChart x).target := by
    rw [hx]
    exact ktActualChartArgument_is_target q
  rw [← hx]
  have hf : ContDiffOn ℝ ∞ (f.1 ∘ (ktComplexChart x).symm) (ktComplexChart x).target := f.2 x
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  exact (hf.contDiffAt ((ktComplexChart x).open_target.mem_nhds hq)).differentiableAt hn

/-- The preferred-chart derivative is exactly the usual derivative in
every original chart, by the actual transition chain rule. -/
theorem ktActualChartwiseDerivative_primitive (f : KTChartwiseSmoothFunction) :
    KTAtlasIsPrimitive f.1 (ktActualChartwiseDerivative f.1) := by
  intro x w hw
  let q := (ktComplexChart x).symm w
  let C := chartAt KTComplex q
  have hc : C ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
  obtain ⟨y,hy⟩ := hc
  let T := ktComplexTransition x y
  have hqy : q ∈ (ktComplexChart y).source := by
    rw [hy]
    exact mem_chart_source KTComplex q
  have hT : w ∈ T.source := by
    change w ∈ ((ktComplexChart x).symm.trans (ktComplexChart y)).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hw,hqy⟩
  have hCy : T w = C q := by
    change ktComplexChart y q = C q
    rw [hy]
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hT' : DifferentiableAt ℝ T w := by
    exact (((ktComplexTransition_contDiffOn x y ω).restrict_scalars ℝ).contDiffAt
      (T.open_source.mem_nhds hT)).differentiableAt hn
  have hf : DifferentiableAt ℝ (f.1 ∘ C.symm) (T w) := by
    rw [hCy]
    exact ktChartwiseSmoothFunction_preferred f q
  have he : f.1 ∘ (ktComplexChart x).symm =ᶠ[𝓝 w] (f.1 ∘ C.symm) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hT] with t ht
    have hy' : (ktComplexChart x).symm t ∈ (ktComplexChart y).source := by
      change t ∈ ((ktComplexChart x).symm.trans (ktComplexChart y)).source at ht
      rw [OpenPartialHomeomorph.trans_source] at ht
      exact ht.2
    change f.1 ((ktComplexChart x).symm t) = f.1 (C.symm (ktComplexChart y ((ktComplexChart x).symm t)))
    rw [← hy,(ktComplexChart y).left_inv hy']
  have hd := ((hf.hasFDerivAt.comp w hT'.hasFDerivAt).congr_of_eventuallyEq he)
  have heT : T = C ∘ (ktComplexChart x).symm := by
    funext t
    change ktComplexChart y ((ktComplexChart x).symm t) = C ((ktComplexChart x).symm t)
    rw [hy]
  refine ⟨hd.differentiableAt,hd.fderiv.trans ?_⟩
  change (fderiv ℝ (f.1 ∘ C.symm) (T w)).comp (fderiv ℝ T w) =
    (fderiv ℝ (f.1 ∘ C.symm) (C q)).comp (fderiv ℝ (C ∘ (ktComplexChart x).symm) w)
  rw [hCy,heT]

theorem ktActualChartwiseDerivative_smooth_closed (f : KTChartwiseSmoothFunction) :
    KTAtlasOneFormSmooth (ktActualChartwiseDerivative f.1) ∧
      KTAtlasOneFormClosed (ktActualChartwiseDerivative f.1) := by
  let α := ktActualChartwiseDerivative f.1
  have h (x : Phase) (w : KTComplex) (hw : w ∈ (ktComplexChart x).target) :
      ktActualChartFormCoefficients α x w = fderiv ℝ (f.1 ∘ (ktComplexChart x).symm) w :=
    ((ktActualChartwiseDerivative_primitive f) x w hw).2.symm
  refine ⟨?_,?_⟩
  · intro x
    have hf : ContDiffOn ℝ ∞ (f.1 ∘ (ktComplexChart x).symm) (ktComplexChart x).target := f.2 x
    exact (hf.fderiv_of_isOpen (ktComplexChart x).open_target (by simp)).congr (h x)
  · intro x w hw u v
    have hf : ContDiffOn ℝ ∞ (f.1 ∘ (ktComplexChart x).symm) (ktComplexChart x).target := f.2 x
    have hN : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target :=
      (ktComplexChart x).open_target.mem_nhds hw
    have hlocal : ktActualChartFormCoefficients α x =ᶠ[𝓝 w] fderiv ℝ (f.1 ∘ (ktComplexChart x).symm) :=
      hN.mono fun t ht => h x t ht
    have hEq : fderiv ℝ (ktActualChartFormCoefficients α x) w =
        fderiv ℝ (fderiv ℝ (f.1 ∘ (ktComplexChart x).symm)) w := hlocal.fderiv_eq
    have hle : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    have hsym := (hf.contDiffAt ((ktComplexChart x).open_target.mem_nhds hw)).isSymmSndFDerivAt hle
    change fderiv ℝ (ktActualChartFormCoefficients α x) w u v -
      fderiv ℝ (ktActualChartFormCoefficients α x) w v u = 0
    rw [hEq,hsym.eq u v,sub_self]

/-- The literal smooth degree-zero to closed degree-one map. -/
def ktActualChartwiseExteriorDerivativeZero :
    KTChartwiseSmoothFunction →ₗ[ℝ] KTClosedChartwiseOneForm where
  toFun f := ⟨ktActualChartwiseDerivative f.1,ktActualChartwiseDerivative_smooth_closed f⟩
  map_add' f g := by
    apply Subtype.ext
    funext q
    exact fderiv_add (ktChartwiseSmoothFunction_preferred f q) (ktChartwiseSmoothFunction_preferred g q)
  map_smul' a f := by
    apply Subtype.ext
    funext q
    exact fderiv_const_smul (ktChartwiseSmoothFunction_preferred f q) a

/-- Exact means the range of the actual global ordinary derivative. -/
def ktChartwiseExactSubmodule : Submodule ℝ KTClosedChartwiseOneForm :=
  LinearMap.range ktActualChartwiseExteriorDerivativeZero

theorem ktActualChartwiseDerivative_unique (f : KTChartwiseSmoothFunction)
    (α : KTNativeOneForm) (h : KTAtlasIsPrimitive f.1 α) :
    α = ktActualChartwiseDerivative f.1 := by
  funext q
  let C := chartAt KTComplex q
  have hc : C ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
  obtain ⟨x,hx⟩ := hc
  have hw : C q ∈ (ktComplexChart x).target := by
    rw [hx]
    exact ktActualChartArgument_is_target q
  have h0 := (h x (C q) hw).2
  unfold ktActualChartFormCoefficients at h0
  rw [hx] at h0
  have he : C.symm (C q) = q := C.left_inv (mem_chart_source KTComplex q)
  change fderiv ℝ (f.1 ∘ C.symm) (C q) =
    (α (C.symm (C q))).comp
      (fderiv ℝ (chartAt KTComplex (C.symm (C q)) ∘ C.symm) (C q)) at h0
  rw [he] at h0
  have er : C ∘ C.symm =ᶠ[𝓝 (C q)] id := by
    filter_upwards [C.open_target.mem_nhds (ktActualChartArgument_is_target q)] with w hw'
    exact C.right_inv hw'
  have ed : fderiv ℝ (C ∘ C.symm) (C q) = fderiv ℝ id (C q) := er.fderiv_eq
  rw [ed,fderiv_id,ContinuousLinearMap.comp_id] at h0
  exact h0.symm

theorem ktChartwiseExact_mem_iff_global_smooth_primitive (α : KTClosedChartwiseOneForm) :
    α ∈ ktChartwiseExactSubmodule ↔
      ∃ f : ActualKTQuotient → ℝ, ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f ∧
        KTAtlasIsPrimitive f (α : KTNativeOneForm) := by
  constructor
  · rintro ⟨f,he⟩
    refine ⟨f.1,ktChartwiseSmoothFunction_contMDiff f,?_⟩
    rw [← he]
    exact ktActualChartwiseDerivative_primitive f
  · rintro ⟨f,hf,hp⟩
    let g : KTChartwiseSmoothFunction :=
      ⟨f,(ktChartwiseSmoothFunction_mem_iff_native f).mpr hf⟩
    use g
    apply Subtype.ext
    exact (ktActualChartwiseDerivative_unique g (α : KTNativeOneForm) hp).symm

#print axioms ktActualChartwiseDerivative_primitive
#print axioms ktActualChartwiseDerivative_smooth_closed
#print axioms ktActualChartwiseExteriorDerivativeZero
#print axioms ktChartwiseExact_mem_iff_global_smooth_primitive

end CannasHarness.Ch17ActualKodairaThurston

import CannasHarness.CodexAIGCChapter30NativeDeRhamFlowCurvature
import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalDescent

/-! Smooth descent on the actual base, with native local sections;
the genuine connection curvature descends to a smooth closed two-form. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  {a : NativeCircleAction E M}

namespace NativeCircleProjection

variable (P : NativeCircleProjection (F := F) a B)

/-- The chosen sections are smooth on their actual local domains, as
for a genuine smooth principal trivialization. -/
def SectionsSmoothOnOpen : Prop :=
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (P.sectionAt b) U

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
private theorem section_pullback_pullback_eventually {k : ℕ} (α : Form F B k)
    {b : B} {U : Set B} (hU : IsOpen U) (hb : b ∈ U)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (P.sectionAt b) U) :
    ∀ᶠ z in 𝓝 b, (Form.pullback (E := F) (P.sectionAt b) (Form.pullback (E := E) P.proj α)) z = α z := by
  let s := P.sectionAt b
  obtain ⟨V,hV,hVo,hbV⟩ := mem_nhds_iff.mp (P.sectionInverse b)
  filter_upwards [hU.mem_nhds hb, hVo.mem_nhds hbV] with z hz hzV
  have H : P.proj ∘ s =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hzV) (fun _ hr => hV hr)
  have H₀ : P.proj (s z) = z := hV hzV
  have he := mfderiv_comp z ((P.smooth (s z)).mdifferentiableAt (by simp))
    (((hs z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [H.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F)), mfderiv_id] at he
  let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s z
  let dp : E →L[ℝ] F := P.projD (s z)
  have hi : dp.comp ds = ContinuousLinearMap.id ℝ F := he.symm
  let A (w : B) : NativeAlt F k := α w
  apply ContinuousAlternatingMap.ext
  intro v
  change A (P.proj (s z)) (fun i => dp (ds (v i))) = A z v
  rw [H₀]
  congr 1
  exact funext (fun i => DFunLike.congr_fun hi (v i))

/-- A smooth basic tensor descends to a smooth form, not just a tensor. -/
theorem descend_isSmooth (H : P.SectionsSmoothOnOpen) {k : ℕ} (β : Form E M k)
    (hs : β.IsSmooth) (hI : a.Invariant β) (hH : a.Horizontal β) :
    (P.descend β).IsSmooth := by
  intro p y hy
  let b := (chartAt F p).symm y
  obtain ⟨U,hU,hb,hsU⟩ := H b
  let s := P.sectionAt b
  have he := P.section_pullback_pullback_eventually (P.descend β) hU hb hsU
  rw [P.pullback_descend _ hI hH] at he
  have hcx : ContinuousAt (chartAt F p).symm y := (chartAt F p).continuousAt_symm hy
  have he' : Form.inChart (Form.pullback (E := F) s β) p =ᶠ[𝓝 y]
      Form.inChart (P.descend β) p := by
    filter_upwards [hcx.eventually he] with z hz
    let L : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F p).symm z
    exact congrArg (fun A : NativeAlt F k => A.compContinuousLinearMap L) hz
  have h := nativePullback_isSmoothOnChart β hs hsU hU p y hy hb
  exact (h.congr_of_eventuallyEq he'.symm).contDiffWithinAt

/-- The actual unique smooth descent of a normalized connection curvature. -/
def descendedCurvature (θ : NativeCircleConnection a) : Form F B 2 :=
  P.descend θ.oneForm.exteriorDerivative

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem pullback_descendedCurvature (θ : NativeCircleConnection a) :
    Form.pullback (E := E) P.proj (P.descendedCurvature θ) = θ.oneForm.exteriorDerivative :=
  P.pullback_descend _ θ.curvature_invariant θ.curvature_horizontal

theorem descendedCurvature_isSmooth (H : P.SectionsSmoothOnOpen) (θ : NativeCircleConnection a) :
    (P.descendedCurvature θ).IsSmooth :=
  P.descend_isSmooth H _ θ.curvature_smooth θ.curvature_invariant θ.curvature_horizontal

theorem descendedCurvature_d_zero (H : P.SectionsSmoothOnOpen) (θ : NativeCircleConnection a) :
    (P.descendedCurvature θ).exteriorDerivative = 0 := by
  apply P.pullback_injective
  change Form.pullback (E := E) P.proj (P.descendedCurvature θ).exteriorDerivative =
    Form.pullback (E := E) P.proj (0 : Form F B 3)
  rw [← nativeExteriorDerivative_pullback _ (P.descendedCurvature_isSmooth H θ) P.smooth,
    P.pullback_descendedCurvature, nativeExteriorDerivative_squared _ θ.smooth]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  simp [Form.pullback]

end NativeCircleProjection

end CannasHarness.Smooth.Ch30CartanPrincipal

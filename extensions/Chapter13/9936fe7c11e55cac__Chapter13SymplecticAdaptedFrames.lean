import CannasHarness.Chapter13BundleLocalNormalization
import CannasHarness.Chapter13BundleLinearClassification
import CannasHarness.Chapter13SmoothInvertibleFrame

/-! # Native actual adapted frames for a smooth symplectic vector bundle
The local operator is constructed from the polar root, classified once at
each center, and realized by an actual smooth linear bundle trivialization.
The model form is common across all centers and connected components. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13SymplecticAdaptedFrames
open Ch13Bundle Ch13RawTwoFormPairing Ch13FormPullbackSmooth
  Ch13BundleLocalNormalization Ch13BundleLinearClassification
  Ch13SmoothInvertibleFrame Ch13SymplecticAtlasToForm
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)

/-- The faithful adapted-frame existence, with no frame or congruence
supplied as an assumption. -/
theorem exists_adaptedFrame (w : SymplecticVectorBundle (E := E) (F := F) B)
    (std : TwoForm F) (hstd : ∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0) (a : M) :
    ∃ f : SmoothBundleFrame (E := E) (F := F) B,
      a ∈ f.chart.baseSet ∧
      letI := f.linear
      ∀ x ∈ f.chart.baseSet, ∀ u v : F,
        w.form x ![f.chart.symmL ℝ x u,f.chart.symmL ℝ x v] = std ![u,v] := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨U,hU,ha,hsub,hN,hNi,hPair⟩ := normalized_neighborhood B w a
  have hN0 := coefficient_nondegenerate B w a a (mem_baseSet_trivializationAt F B a)
  obtain ⟨C,hC⟩ := exists_symplecticEquiv std (formInTrivialization B w.form a a) hstd hN0
  let R : M → F →L[ℝ] F := fun x => (normalization B w a x).comp C.toContinuousLinearMap
  have hR : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ R U := hN.clm_comp contMDiffOn_const
  have hRi : ∀ x ∈ U, (R x).IsInvertible := by
    intro x hx
    exact (hNi x hx).comp ⟨C,rfl⟩
  obtain ⟨f,hbase,hf⟩ := frame_of_invertible B a U hU hsub R hR hRi
  refine ⟨f,?_,?_⟩
  · rw [hbase]
    exact ha
  · letI := f.linear
    intro x hx u v
    have hxU : x ∈ U := by rwa [hbase] at hx
    rw [hf x hxU u,hf x hxU v]
    have he : w.form x ![(trivializationAt F B a).symmL ℝ x (R x u),
        (trivializationAt F B a).symmL ℝ x (R x v)] =
        formInTrivialization B w.form a x ![R x u,R x v] :=
      (pullback_eval (w.form x) _ _ _).symm
    rw [he]
    change formInTrivialization B w.form a x
      ![normalization B w a x (C u),normalization B w a x (C v)] = _
    rw [hPair x hxU]
    have hc := congrArg (fun t : TwoForm F => t ![u,v]) hC
    rw [pullback_eval] at hc
    exact hc

/-- Actual transition operators between the constructed frames preserve
the same standard alternating form on every genuine overlap. -/
theorem symplecticFrameAtlas (w : SymplecticVectorBundle (E := E) (F := F) B)
    (std : TwoForm F) (hstd : ∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0) :
    HasSymplecticFrameAtlas (E := E) B std := by
  classical
  choose frames hcover hpair using exists_adaptedFrame B w std hstd
  refine ⟨frames,hcover,?_⟩
  intro a b
  letI := (frames a).linear
  letI := (frames b).linear
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0,z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz,pullback_eval]
  let T := (frames a).chart.coordChangeL ℝ (frames b).chart x
  have ht (u : F) : (frames b).chart.symmL ℝ x (T u) = (frames a).chart.symmL ℝ x u := by
    change (frames b).chart.symmL ℝ x ((frames a).chart.coordChangeL ℝ (frames b).chart x u) = _
    rw [coordChange_eval B _ _ x hx]
    exact (frames b).chart.symmL_continuousLinearMapAt (R := ℝ) hx.2 _
  change std ![T (z 0),T (z 1)] = std ![z 0,z 1]
  rw [← hpair b x hx.2 (T (z 0)) (T (z 1)),ht (z 0),ht (z 1)]
  exact hpair a x hx.1 _ _

/-- On a nonempty base the reference model form is obtained from an actual
fiber; no even-dimensional standard form is separately supplied. -/
theorem exists_standard_and_atlas [Nonempty M]
    (w : SymplecticVectorBundle (E := E) (F := F) B) :
    ∃ std : TwoForm F,
      (∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0) ∧
      HasSymplecticFrameAtlas (E := E) B std := by
  obtain ⟨q⟩ := ‹Nonempty M›
  let std : TwoForm F := formInTrivialization (F := F) B w.form q q
  have hn : ∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0 :=
    coefficient_nondegenerate B w q q (mem_baseSet_trivializationAt F B q)
  exact ⟨std,hn,symplecticFrameAtlas B w std hn⟩
end CannasHarness.Smooth.Ch13SymplecticAdaptedFrames

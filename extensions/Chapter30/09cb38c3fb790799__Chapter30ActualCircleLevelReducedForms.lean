import CannasHarness.Chapter30ActualCircleReducedLevelEmbedding
import CannasHarness.CodexAIGCSlices

/-! Original Chapter 30: exact reduction equations on genuine
whole moment levels, and actual smooth quotient comparison with
every other native principal reduction of those same levels. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch25BasicDescent

variable {F E H M Z B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  {μ : M→ℝ} (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) {c : ℝ}
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IB" => 𝓘(ℝ,H)
local notation "N" => Z×nativeMomentInterval c
local notation "T" => nativeMomentBand μ hμ.continuous c
local instance (priority := 10) actualReducedLevelChart :
    ChartedSpace (F×ℝ) N := prodChartedSpace F Z ℝ (nativeMomentInterval c)
local instance actualReducedLevelManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [FiniteDimensional ℝ H] [IsManifold IB ∞ B] in
/-- The actual reduction equation on the literal original t level. -/
theorem actual_circle_pullback_original_level_affine
    (d : Diffeomorph IH IE N T ∞) (w : SymplecticForm E M)
    (π : Z→B) (omega β : Form H B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hD : (Form.pullback (fun p => (d p:M)) w.form : Form (F×ℝ) N 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (t : nativeMomentInterval c) :
    (Form.pullback (actualCircleOriginalLevelMap hμ d t) w.form : Form F Z 2)=
      Form.pullback π (omega-(t:ℝ) • β) := by
  let f : N→M := fun p => (d p:M)
  let s : Z→N := actualNativeCircleReductionSlice t
  have hf : ContMDiff IH IE ∞ f := contMDiff_subtype_val.comp d.contMDiff
  have hs : ContMDiff IF IH ∞ s := actual_native_circle_reduction_slice_smooth t
  change (Form.pullback (f ∘ s) w.form : Form F Z 2)=_
  rw [actual_native_form_pullback_comp s f hs hf w.form]
  change (Form.pullback s (Form.pullback (fun p => (d p:M)) w.form : Form (F×ℝ) N 2) : Form F Z 2)=_
  rw [hD]
  change (Form.pullback (actualNativeCircleReductionSlice t) (actualNativeCouplingForm
      (Form.pullback π omega) α) : Form F Z 2)=_
  rw [actual_native_circle_coupling_slice_pullback _ α hα t,actual_circle_affine_reduced_pullback omega β α (t:ℝ) hβ]

section Compare

variable {G K L Y Q : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup IR ∞ G]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
  [T2Space M]
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)

omit [FiniteDimensional ℝ H] [IsManifold IB ∞ B] in
/-- The genuine reduction at the same original level, if given
in any native principal atlas, is symplectomorphic to the model
reduction. The result contains both form transport directions,
and the actual commuting quotient diagram. -/
theorem actual_circle_native_quotient_level_comparison
    (hProper : IsProperMap μ) (ψ : SmoothAction ℝ G E M)
    (φ : SmoothAction ℝ G F Z) (φt : SmoothAction ℝ G K Y)
    (π : Z→B) (πt : Y→Q)
    (hπ : IsPrincipalBundle (F:=H) φ π) (hπt : IsPrincipalBundle (F:=L) φt πt)
    (d : Diffeomorph IH IE N T ∞) (hMoment : ∀ p : N, μ (d p:M)=(p.2:ℝ))
    (hEd : ∀ g (z : Z) (t : nativeMomentInterval c), (d (φ.action g z,t):M)=ψ.action g (d (z,t):M))
    (t : nativeMomentInterval c) (j : ClosedSubmanifold K Y E M)
    (hj : range j.inclusion=μ ⁻¹' {(t:ℝ)})
    (hJ : ∀ g y, j.inclusion (φt.action g y)=ψ.action g (j.inclusion y))
    (w : SymplecticForm E M) (wt : SymplecticForm L Q)
    (hReduced : IsReducedSymplecticForm (EZ:=K) (EQ:=L) j.inclusion πt w wt)
    (omega : Form H B 2)
    (hReducedModel : (Form.pullback (actualCircleOriginalLevelMap hμ d t) w.form : Form F Z 2)=
      Form.pullback π omega) :
    ∃ (u : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
      (∀ z, j.inclusion (u z)=actualCircleOriginalLevelMap hμ d t z) ∧
      (∀ z, f (π z)=πt (u z)) ∧
      (Form.pullback f wt.form : Form H B 2)=omega ∧
      (Form.pullback f.symm omega : Form L Q 2)=wt.form := by
  obtain ⟨u,hu⟩ := actual_circle_original_level_diffeomorphism hμ hProper j t hj d hMoment
  have hU (g : G) (z : Z) : u (φ.action g z)=φt.action g (u z) := by
    apply j.closedEmbedding.2.1
    rw [hu,hJ,hu]
    exact hEd g z t
  obtain ⟨f,hF,_hI⟩ := actual_native_principal_quotient_diffeomorphism hπ hπt u hU
  have hRedT : (Form.pullback j.inclusion w.form : Form K Y 2)=
      Form.pullback πt wt.form := hReduced
  have formEq : (Form.pullback f wt.form : Form H B 2)=omega := by
    apply principalFormPullback_injective hπ 2
    rw [← actual_native_form_pullback_comp π f hπ.projection_smooth f.contMDiff wt.form,
      show f ∘ π=πt ∘ u from funext hF,
      actual_native_form_pullback_comp u πt u.contMDiff hπt.projection_smooth wt.form,
      ← hRedT,
      ← actual_native_form_pullback_comp u j.inclusion u.contMDiff j.closedEmbedding.1.1 w.form,
      show j.inclusion ∘ u=actualCircleOriginalLevelMap hμ d t from funext hu]
    exact hReducedModel
  refine ⟨u,f,hu,hF,formEq,?_⟩
  rw [←formEq,←actual_native_form_pullback_comp f.symm f f.symm.contMDiff f.contMDiff wt.form,
    show f ∘ f.symm=id from funext f.apply_symm_apply]
  funext p
  apply ContinuousAlternatingMap.ext
  intro vv
  change wt.form p (fun k => (show L→L[ℝ] L from mfderiv IQ IQ id p) (vv k))=wt.form p vv
  rw [mfderiv_id]
  rfl

end Compare

#print axioms actual_circle_pullback_original_level_affine
#print axioms actual_circle_native_quotient_level_comparison

end CannasHarness.Smooth.Ch30ActualCircleCoupling

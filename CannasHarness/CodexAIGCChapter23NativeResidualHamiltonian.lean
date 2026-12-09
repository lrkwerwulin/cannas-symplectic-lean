import CannasHarness.CodexAIGCChapter23MWMTheorem
import CannasHarness.CodexAIGCUnnumbered24ResidualSymplectic
import CannasHarness.CodexAIGCUnnumbered24SecondMomentSmooth

/-! Cannas da Silva §23.3 PDF154:b002, with the level-preservation
hypothesis supplied by cross invariance of the first moment map:
the actual residual action and actual descended moment are Hamiltonian
on the native Marsden–Weinstein quotient. We make this extra
hypothesis explicit (in particular, no implicit connectedness). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [CompactSpace G₁] [ChartedSpace D₁ G₁]
  [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {η : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ} {μ₂ : M → D₂ →L[ℝ] ℝ}

local notation "Z" => ProductReductionFirstLevel μ₁
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D₁ →L[ℝ] ℝ)))
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q - Module.finrank ℝ D₁))

omit [FiniteDimensional ℝ D₂] [CompactSpace G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [LieGroup 𝓘(ℝ,D₂) ∞ G₂] [T2Space M] in
/-- The actual secondary action restricts smoothly to the unchanged
regular-zero atlas using its ambient lift. -/
theorem nativeResidualOnLevel_smooth (h₁ : IsMomentMap ψ₁ η μ₁)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) μ₁ p.val))
    (hi₁ : ∀ (g : G₂) (p : M), μ₁ (ψ₂.action g p) = μ₁ p) :
    letI := regularFiberChartedSpace (E := E) μ₁ 0 h₁.smooth hr
    ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,Q)) 𝓘(ℝ,Q) ∞
      (fun gx : G₂ × Z ↦ productReductionResidualOnLevel hi₁ gx.1 gx.2) := by
  letI := regularFiberChartedSpace (E := E) μ₁ 0 h₁.smooth hr
  letI : ChartedSpace (D₂ × Q) (G₂ × Z) :=
    (inferInstance : ChartedSpace (ModelProd D₂ Q) (G₂ × Z))
  rw [← modelWithCornersSelf_prod]
  apply regularFiber_contMDiff_of_val μ₁ 0 h₁.smooth hr
  rw [modelWithCornersSelf_prod]
  have hι := regularFiberInclusion_contMDiff (E := E) μ₁ 0 h₁.smooth hr
  exact ψ₂.smooth.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd))

/-- The existing literal residual quotient action is native smooth in
the actual atlas of the first reduction, without supplied geometry. -/
def nativeResidualSmoothAction (h₁ : IsMomentMap ψ₁ η μ₁)
    (hf : ∀ p : Z, ∀ g : G₁, ψ₁.action g p.val = p.val → g = 1)
    (hi₁ : ∀ (g : G₂) (p : M), μ₁ (ψ₂.action g p) = μ₁ p)
    (hc : ∀ (g : G₁) (k : G₂) (p : M),
      ψ₁.action g (ψ₂.action k p) = ψ₂.action k (ψ₁.action g p)) :
    let hr := momentZero_regular_of_free ψ₁ η μ₁ h₁ hf
    letI : ChartedSpace F (ProductReductionFirstQuotient h₁) :=
      regularZeroNativeQuotientChartedSpace ψ₁ η μ₁ h₁ hr hf
    SmoothAction D₂ G₂ F (ProductReductionFirstQuotient h₁) := by
  let hr := momentZero_regular_of_free ψ₁ η μ₁ h₁ hf
  let cZ := regularFiberChartedSpace (E := E) μ₁ 0 h₁.smooth hr
  let cQ : ChartedSpace F (ProductReductionFirstQuotient h₁) := regularZeroNativeQuotientChartedSpace ψ₁ η μ₁ h₁ hr hf
  letI := cZ
  letI := cQ
  letI : MulAction G₁ Z := zeroLevelAction h₁
  letI : MulAction G₂ (ProductReductionFirstQuotient h₁) :=
    productReductionResidualMulAction h₁ hi₁ hc
  refine ⟨productReductionResidualAction h₁ hi₁ hc,one_smul G₂,mul_smul,?_⟩
  apply productReductionResidualAction_smooth_of_localSections h₁ cZ cQ hi₁ hc
    (regularZeroNativeQuotientProjection_contMDiff ψ₁ η μ₁ h₁ hr hf)
    (nativeResidualOnLevel_smooth h₁ hr hi₁)
  intro b
  obtain ⟨U,s,hU,hb,hs,hπ,_⟩ :=
    exists_nativeOrbitQuotientSmoothSection (regularZeroNativeOrbitData ψ₁ η μ₁ h₁ hr hf) b
  exact ⟨U,s,hU,hb,hs,hπ⟩

/-- On the actual native quotient the second moment satisfies the
full equivariant moment-map API and the action preserves the reduced form.
Cross invariance of μ₁ is an explicit level-preservation hypothesis. -/
theorem nativeResidualHamiltonian (h₁ : IsMomentMap ψ₁ η μ₁) (h₂ : IsMomentMap ψ₂ η μ₂)
    (hS₁ : ψ₁.IsSymplectic η) (hS₂ : ψ₂.IsSymplectic η)
    (hf : ∀ p : Z, ∀ g : G₁, ψ₁.action g p.val = p.val → g = 1)
    (hi₁ : ∀ (g : G₂) (p : M), μ₁ (ψ₂.action g p) = μ₁ p)
    (hi₂ : ∀ (g : G₁) (p : M), μ₂ (ψ₁.action g p) = μ₂ p)
    (hc : ∀ (g : G₁) (k : G₂) (p : M),
      ψ₁.action g (ψ₂.action k p) = ψ₂.action k (ψ₁.action g p)) :
    let hr := momentZero_regular_of_free ψ₁ η μ₁ h₁ hf
    letI : ChartedSpace F (ProductReductionFirstQuotient h₁) :=
      regularZeroNativeQuotientChartedSpace ψ₁ η μ₁ h₁ hr hf
    letI : IsManifold 𝓘(ℝ,F) ∞ (ProductReductionFirstQuotient h₁) :=
      regularZeroNativeQuotientIsManifold ψ₁ η μ₁ h₁ hr hf
    let A := nativeResidualSmoothAction h₁ hf hi₁ hc
    let ηr := regularZeroNativeSymplecticForm ψ₁ η μ₁ h₁ hr hf hS₁
    A.IsSymplectic ηr ∧ IsMomentMap A ηr (productReductionSecondMoment h₁ hi₂) ∧
    productReductionSecondMoment h₁ hi₂ ∘ productReductionFirstProjection h₁ =
      μ₂ ∘ (Subtype.val : Z → M) := by
  let hr := momentZero_regular_of_free ψ₁ η μ₁ h₁ hf
  let cZ := regularFiberChartedSpace (E := E) μ₁ 0 h₁.smooth hr
  let B := ProductReductionFirstQuotient h₁
  let cQ : ChartedSpace F B := regularZeroNativeQuotientChartedSpace ψ₁ η μ₁ h₁ hr hf
  letI := cZ
  letI := cQ
  let hz := regularFiberIsManifold (E := E) μ₁ 0 h₁.smooth hr
  let hq : IsManifold 𝓘(ℝ,F) ∞ B := regularZeroNativeQuotientIsManifold ψ₁ η μ₁ h₁ hr hf
  letI := hz
  letI := hq
  letI : MulAction G₁ Z := zeroLevelAction h₁
  let A := nativeResidualSmoothAction h₁ hf hi₁ hc
  let ηr : SymplecticForm F B := regularZeroNativeSymplecticForm ψ₁ η μ₁ h₁ hr hf hS₁
  let π : Z → B := productReductionFirstProjection h₁
  let ι : Z → M := Subtype.val
  let μr : B → D₂ →L[ℝ] ℝ := productReductionSecondMoment h₁ hi₂
  have hι : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ ι := regularFiberInclusion_contMDiff (E := E) μ₁ 0 h₁.smooth hr
  have hπ : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,F) ∞ π :=
    regularZeroNativeQuotientProjection_contMDiff ψ₁ η μ₁ h₁ hr hf
  have hlevel := nativeResidualOnLevel_smooth h₁ hr hi₁
  have hpb := regularZeroNativeQuotient_isPrincipalBundle ψ₁ η μ₁ h₁ hr hf
  have hpull : Form.pullback (E := Q) π ηr.form = Form.pullback (E := Q) ι η.form :=
    regularZeroNativeSymplecticForm_pullback ψ₁ η μ₁ h₁ hr hf hS₁
  have hsy : A.IsSymplectic ηr :=
    productReductionResidualAction_preserves_reducedForm h₁ hi₁ hc cZ cQ hS₂ hz hq
      ⟨regularZeroSmoothAction ψ₁ η μ₁ h₁ hr,hpb⟩ hι hlevel ηr hpull
  have hμ : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ μr :=
    productReductionSecondMoment_smooth_of_localSections h₁ cZ cQ h₂ hi₂ hι (by
      intro b
      obtain ⟨U,s,hU,hb,hs,hsec,_⟩ :=
        exists_nativeOrbitQuotientSmoothSection (regularZeroNativeOrbitData ψ₁ η μ₁ h₁ hr hf) b
      exact ⟨U,s,hU,hb,hs,hsec⟩)
  refine ⟨hsy,⟨hμ,?_,?_⟩,productReductionSecondMoment_projection h₁ hi₂⟩
  · intro X b
    refine Quotient.inductionOn b ?_
    intro p u
    let p' : Z := p
    let dπ : Q →L[ℝ] F := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,F) π p'
    let dι : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) ι p'
    have hsurj : Function.Surjective dπ :=
      (regularZeroNativeQuotientDifferential_surjective_ker ψ₁ η μ₁ h₁ hr hf p').1
    obtain ⟨v,rfl⟩ := hsurj u
    let f : G₂ → Z := fun k ↦ productReductionResidualOnLevel hi₁ k p'
    let g : G₂ → M := fun k ↦ ψ₂.action k p'.val
    let k : G₂ → B := fun k ↦ A.action k (π p')
    have hfs : ContMDiff 𝓘(ℝ,D₂) 𝓘(ℝ,Q) ∞ f :=
      hlevel.comp (contMDiff_id.prodMk contMDiff_const)
    have hb : f (1 : G₂) = p' := Subtype.ext (ψ₂.one _)
    let Y : Q := mfderiv 𝓘(ℝ,D₂) 𝓘(ℝ,Q) f 1 X
    have hYπ : A.fundamental X (π p') = dπ Y := by
      have h := mfderiv_comp (1 : G₂)
        (hπ.mdifferentiableAt (x := f 1) (by simp)) (hfs.mdifferentiableAt (by simp))
      have hcomp : π ∘ f = k := funext fun _ ↦ rfl
      rw [hcomp,hb] at h
      exact congrArg (fun L : D₂ →L[ℝ] F ↦ L X) h
    have hYι : ψ₂.fundamental X p'.val = dι Y := by
      have h := mfderiv_comp (1 : G₂)
        (hι.mdifferentiableAt (x := f 1) (by simp)) (hfs.mdifferentiableAt (by simp))
      have hcomp : ι ∘ f = g := rfl
      rw [hcomp,hb] at h
      exact congrArg (fun L : D₂ →L[ℝ] E ↦ L X) h
    let m : M → ℝ := fun x ↦ μ₂ x X
    let n : B → ℝ := fun x ↦ μr x X
    let ε : (D₂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ m := ε.contDiff.contMDiff.comp h₂.smooth
    have hn : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ n := ε.contDiff.contMDiff.comp hμ
    have hcomp : n ∘ π = m ∘ ι := rfl
    have hdn := mfderiv_comp p' (hn.mdifferentiableAt (x := π p') (by simp))
      (hπ.mdifferentiableAt (by simp))
    have hdm := mfderiv_comp p' (hm.mdifferentiableAt (x := ι p') (by simp))
      (hι.mdifferentiableAt (by simp))
    rw [hcomp] at hdn
    have hdnm : mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) n (π p') (dπ v) =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m p'.val (dι v) :=
      congrArg (fun L : Q →L[ℝ] ℝ ↦ L v) (hdn.symm.trans hdm)
    have hω := congrFun hpull p'
    let β : F [⋀^Fin 2]→L[ℝ] ℝ := ηr.form (π p')
    let Ω : E [⋀^Fin 2]→L[ℝ] ℝ := η.form p'.val
    change β.compContinuousLinearMap dπ = Ω.compContinuousLinearMap dι at hω
    have hω' := DFunLike.congr_fun hω (![Y,v] : Fin 2 → Q)
    have hπvec : dπ ∘ (![Y,v] : Fin 2 → Q) = ![dπ Y,dπ v] := by
      funext j
      fin_cases j <;> rfl
    have hιvec : dι ∘ (![Y,v] : Fin 2 → Q) = ![dι Y,dι v] := by
      funext j
      fin_cases j <;> rfl
    change β (dπ ∘ ![Y,v]) = Ω (dι ∘ ![Y,v]) at hω'
    rw [hπvec,hιvec] at hω'
    change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) n (π p') (dπ v) =
      ηr.form.eval₂ (π p') (A.fundamental X (π p')) (dπ v)
    rw [hdnm,h₂.hamiltonian X p'.val (dι v),hYι,hYπ]
    exact hω'.symm
  · intro g b
    refine Quotient.inductionOn b ?_
    intro p X
    change μ₂ (ψ₂.action g p.val) X = μ₂ p.val (adjointAtOne (D := D₂) g⁻¹ X)
    exact h₂.equivariant g p.val X

#print axioms nativeResidualHamiltonian
#print axioms nativeResidualOnLevel_smooth
#print axioms nativeResidualSmoothAction

end CannasHarness.Smooth.Ch23ProperSlice

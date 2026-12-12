import CannasHarness.Chapter08RelativeOpenMoserData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08WeinsteinRelativeComplete
open Ch08RelativeOpenMoserData Ch08NativeSymplecticPullback Ch08RelativeNativeFirstJet
open Ch07RelativeMoserComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem ambient_endpoint [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (e : PartialDiffeomorph IE IE M M ∞) (hi : range S.inclusion⊆e.source)
    (hFix : ∀ p : N,e (S.inclusion p)=S.inclusion p)
    (hn : Nonempty (sourceOpen e))
    (θ : PartialDiffeomorph IE IE (sourceOpen e) (sourceOpen e) ∞)
    (hθi : range (sourceSubmanifold S e hi).inclusion⊆θ.source∩θ.target)
    (hθFix : ∀ p : N,θ ((sourceSubmanifold S e hi).inclusion p)=(sourceSubmanifold S e hi).inclusion p)
    (hθPB : ∀ q∈θ.source,Form.pullback (E := E) θ (sourcePullback e w₁).form q=
      (restrict (sourceOpen e) w₀).form q) :
    ∃ r : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆r.source∩r.target ∧
      (∀ p : N,r (S.inclusion p)=S.inclusion p) ∧
      ∀ x∈r.source,Form.pullback (E := E) r w₁.form x=w₀.form x := by
  let U:=sourceOpen e
  let a:=openInclusion (E := E) U hn
  let r:=((a.symm.trans θ).trans a).trans e
  let S':=sourceSubmanifold S e hi
  have hval (x : M) (hx : x∈U) : ((a.invFun x):M)=x := by
    have hx' : x∈a.target := (openInclusion_target (E := E) U hn).symm ▸ hx
    exact a.toPartialEquiv.right_inv hx'
  have hinv (p : N) : a.invFun (S.inclusion p)=S'.inclusion p :=
    Subtype.ext (hval (S.inclusion p) (hi (mem_range_self p)))
  have hsrc (p : N) : S.inclusion p∈r.source := by
    change ((S.inclusion p∈a.target ∧ a.invFun (S.inclusion p)∈θ.source) ∧
      θ (a.invFun (S.inclusion p))∈(univ : Set U)) ∧
        (θ (a.invFun (S.inclusion p)):M)∈e.source
    refine ⟨⟨⟨(openInclusion_target (E := E) U hn).symm ▸ hi (mem_range_self p),?_⟩,mem_univ _⟩,(θ (a.invFun (S.inclusion p))).property⟩
    rw [hinv]
    exact (hθi (mem_range_self p)).1
  have hrFix (p : N) : r (S.inclusion p)=S.inclusion p := by
    change e ((θ (a.invFun (S.inclusion p)):U):M)=S.inclusion p
    rw [hinv,hθFix]
    exact hFix p
  refine ⟨r,?_,hrFix,?_⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨hsrc p,?_⟩
    have h:=r.toPartialEquiv.map_source (hsrc p)
    rwa [hrFix] at h
  intro x hx
  change ((x∈a.target ∧ a.invFun x∈θ.source) ∧ θ (a.invFun x)∈(univ : Set U)) ∧
    (θ (a.invFun x):M)∈e.source at hx
  have hxU : x∈U := by
    have h:=hx.1.1.1
    change x∈(openInclusion (E := E) U hn).target at h
    rwa [openInclusion_target] at h
  let u : U:=a.invFun x
  let f:=sourceMap e
  let D₀ : E→L[ℝ]E:=mfderiv IE IE a.invFun x
  let D₁ : E→L[ℝ]E:=mfderiv IE IE θ u
  let Df : E→L[ℝ]E:=mfderiv IE IE f (θ u)
  have hD₀ : D₀=ContinuousLinearMap.id ℝ E :=
    openInclusion_inverse_derivative (E := E) U hn x hxU
  have hγ : MDifferentiableAt IE IE a.invFun x :=
    a.symm.mdifferentiableAt (by simp) hx.1.1.1
  have hθ : MDifferentiableAt IE IE θ u := θ.mdifferentiableAt (by simp) hx.1.1.2
  have hf : MDifferentiableAt IE IE f (θ u) := (sourceMap_smooth e).mdifferentiableAt (by simp)
  have hG : (mfderiv IE IE (θ ∘ a.invFun) x : E→L[ℝ]E)=D₁.comp D₀ :=
    mfderiv_comp x hθ hγ
  have hR : (mfderiv IE IE r x : E→L[ℝ]E)=Df.comp D₁ := by
    have hTot : (mfderiv IE IE r x : E→L[ℝ]E)=
        Df.comp (mfderiv IE IE (θ ∘ a.invFun) x) :=
      mfderiv_comp x hf (hθ.comp x hγ)
    rw [hG,hD₀] at hTot
    exact hTot
  have hPB:=hθPB u hx.1.1.2
  change ((show Ch13RawTwoFormPairing.TwoForm E from w₁.form (f (θ u))).compContinuousLinearMap Df).compContinuousLinearMap D₁=
    (restrict U w₀).form u at hPB
  rw [restrict_form] at hPB
  have hTensor : (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (f (θ u))).compContinuousLinearMap
      (Df.comp D₁)=(show Ch13RawTwoFormPairing.TwoForm E from w₀.form (u:M)) := by
    convert hPB using 1
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  change (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (f (θ u))).compContinuousLinearMap
    (show E→L[ℝ]E from mfderiv IE IE r x)=(show Ch13RawTwoFormPairing.TwoForm E from w₀.form x)
  rw [hR,hTensor]
  exact congrArg (fun p : M=>(show Ch13RawTwoFormPairing.TwoForm E from w₀.form p)) (hval x hxU)

/-- Cannas ORIGINAL Weinstein relative Lagrangian Theorem8.4.
Actual canonical smooth relative linear first jet, actual Whitney
neighborhood realization, actual native pulled-back forms on a TRUE
open manifold, actual relative Moser correction and actual ambient
composition/inverse are all derived from original hypotheses.
No linear family, tube, first jet, extension, Moser flow or local
symplectic equivalence is left as a premise. EMPTY-INCLUSIVE. -/
theorem weinstein_relative_lagrangian_theorem_8_4 [SigmaCompactSpace M] [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    weinsteinRelativeLagrangianStatement S w₀ w₁ := by
  intro h₀ h₁
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    let e : OpenPartialHomeomorph M M:=OpenPartialHomeomorph.ofSet ∅ isOpen_empty
    refine ⟨e,?_,(fun p=>isEmptyElim p),?_,?_,?_⟩
    · rintro _ ⟨p,_⟩
      exact isEmptyElim p
    · exact contMDiff_id.contMDiffOn
    · exact contMDiff_id.contMDiffOn
    · intro x hx
      exact False.elim hx
  · letI := hN
    obtain ⟨e,hi,hFix,heq⟩:=exists_actual_relative_symplectic_first_jet S w₀ w₁ h₀ h₁
    have hi' : range S.inclusion⊆e.source := fun x hx=>(hi hx).1
    let U:=sourceOpen e
    let S':=sourceSubmanifold S e hi'
    let w₀':=restrict U w₀
    let w₁':=sourcePullback e w₁
    letI : SecondCountableTopology M:=ChartedSpace.secondCountable_of_sigmaCompact E M
    letI : LocallyCompactSpace U:=Manifold.locallyCompact_of_finiteDimensional IE
    letI : SigmaCompactSpace U:=inferInstance
    have hEq' : ∀ p : N,w₀'.form (S'.inclusion p)=w₁'.form (S'.inclusion p) :=
      source_forms_agree S e hi' w₀ w₁ heq
    obtain ⟨θ,hθi,hθFix,hθPB,_⟩:=moser_relative_native_open_endpoint S' w₀' w₁' hEq'
    have hn : Nonempty U:=⟨⟨S.inclusion (Classical.arbitrary N),hi' (mem_range_self _)⟩⟩
    obtain ⟨r,hri,hrFix,hrPB⟩:=ambient_endpoint S w₀ w₁ e hi' hFix hn θ hθi hθFix hθPB
    exact ⟨r.toOpenPartialHomeomorph,hri,hrFix,r.contMDiffOn_toFun,r.contMDiffOn_invFun,hrPB⟩

/-- Strong native-open form of original8.4: the actual partial native
diffeomorphism and an actual native diffeomorphism between its TRUE
open source/target are constructed, with original polarity. -/
theorem weinstein_relative_native_open_endpoint [SigmaCompactSpace M] [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) := by
  obtain ⟨e,hi,hFix,hSmooth,hInv,hPB⟩:=
    weinstein_relative_lagrangian_theorem_8_4 S w₀ w₁ h₀ h₁
  let φ : PartialDiffeomorph IE IE M M ∞:= {
    toPartialEquiv:=e.toPartialEquiv
    open_source:=e.open_source
    open_target:=e.open_target
    contMDiffOn_toFun:=hSmooth
    contMDiffOn_invFun:=hInv }
  exact ⟨φ,hi,hFix,hPB,⟨Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE φ⟩⟩

#print axioms weinstein_relative_native_open_endpoint
#print axioms ambient_endpoint
#print axioms weinstein_relative_lagrangian_theorem_8_4
end CannasHarness.Smooth.Ch08WeinsteinRelativeComplete

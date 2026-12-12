import CannasHarness.Chapter09CotangentTubePullback
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09WeinsteinCotangentEndpoint
open Ch09CanonicalZeroSection Ch09CotangentTubePullback Ch08NativeSymplecticPullback
open Ch08RelativeOpenMoserData Ch08WeinsteinRelativeComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local notation "B" => CotangentModel F
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

/-- Actual composition of a true local cotangent tube and its actual
relative Lagrangian correction, with all true domains and the original
canonical -d lambda polarity retained. This lemma alone is support;
the following theorem constructs every input from original data. -/
theorem cotangent_endpoint
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source)
    (he : ∀ p : N,e (zero p)=S.inclusion p) (hn : Nonempty (tubeOpen e))
    (θ : PartialDiffeomorph IC IC (tubeOpen e) (tubeOpen e) ∞)
    (hθz : range (tubeZeroSubmanifold e hz).inclusion⊆θ.source∩θ.target)
    (hθFix : ∀ p : N,θ (tubeZero e hz p)=tubeZero e hz p)
    (hθPB : ∀ q∈θ.source,Form.pullback (E := B) θ (tubePullback e w).form q=
      (restrict (tubeOpen e) canonicalSymplectic).form q) :
    ∃ r : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N,zero p∈r.source ∧ S.inclusion p∈r.target ∧ r (zero p)=S.inclusion p) ∧
      ∀ q∈r.source,Form.pullback (E := B) r w.form q=canonicalCotangentForm (E := F) (M := N) q := by
  let U:=tubeOpen e
  let a:=openInclusion (E := B) U hn
  let r:=((a.symm.trans θ).trans a).trans e
  have hval (x : C) (hx : x∈U) : ((a.invFun x):C)=x := by
    have hx' : x∈a.target:=(openInclusion_target (E := B) U hn).symm ▸ hx
    exact a.toPartialEquiv.right_inv hx'
  have hinv (p : N) : a.invFun (zero p)=tubeZero e hz p := Subtype.ext (hval _ (hz p))
  have hsrc (p : N) : zero p∈r.source := by
    change ((zero p∈a.target ∧ a.invFun (zero p)∈θ.source) ∧
      θ (a.invFun (zero p))∈(univ : Set U)) ∧ (θ (a.invFun (zero p)):C)∈e.source
    refine ⟨⟨⟨(openInclusion_target (E := B) U hn).symm ▸ hz p,?_⟩,mem_univ _⟩,
      (θ (a.invFun (zero p))).property⟩
    rw [hinv]
    exact (hθz (mem_range_self p)).1
  have hrzero (p : N) : r (zero p)=S.inclusion p := by
    change e ((θ (a.invFun (zero p)):U):C)=S.inclusion p
    rw [hinv,hθFix]
    exact he p
  refine ⟨r,?_,?_⟩
  · intro p
    have ht:=r.toPartialEquiv.map_source (hsrc p)
    rw [hrzero] at ht
    exact ⟨hsrc p,ht,hrzero p⟩
  intro x hx
  change ((x∈a.target ∧ a.invFun x∈θ.source) ∧ θ (a.invFun x)∈(univ : Set U)) ∧
    (θ (a.invFun x):C)∈e.source at hx
  have hxU : x∈U := by
    have h:=hx.1.1.1
    change x∈(openInclusion (E := B) U hn).target at h
    rwa [openInclusion_target] at h
  let u : U:=a.invFun x
  let f:=tubeMap e
  let D₀ : B→L[ℝ]B:=mfderiv IC IC a.invFun x
  let D₁ : B→L[ℝ]B:=mfderiv IC IC θ u
  let Df : B→L[ℝ]E:=mfderiv IC IE f (θ u)
  have hD₀ : D₀=ContinuousLinearMap.id ℝ B:=
    openInclusion_inverse_derivative (E := B) U hn x hxU
  have hγ : MDifferentiableAt IC IC a.invFun x:=a.symm.mdifferentiableAt (by simp) hx.1.1.1
  have hθ : MDifferentiableAt IC IC θ u:=θ.mdifferentiableAt (by simp) hx.1.1.2
  have hf : MDifferentiableAt IC IE f (θ u):=(tubeMap_smooth e).mdifferentiableAt (by simp)
  have hG : (mfderiv IC IC (θ ∘ a.invFun) x : B→L[ℝ]B)=D₁.comp D₀:=mfderiv_comp x hθ hγ
  have hR : (mfderiv IC IE r x : B→L[ℝ]E)=Df.comp D₁ := by
    have hTot : (mfderiv IC IE r x : B→L[ℝ]E)=Df.comp (mfderiv IC IC (θ ∘ a.invFun) x):=
      mfderiv_comp x hf (hθ.comp x hγ)
    rw [hG,hD₀] at hTot
    exact hTot
  have hPB:=hθPB u hx.1.1.2
  change ((show Ch13RawTwoFormPairing.TwoForm E from w.form (f (θ u))).compContinuousLinearMap Df).compContinuousLinearMap D₁=
    (restrict U canonicalSymplectic).form u at hPB
  rw [restrict_form] at hPB
  have hTensor : (show Ch13RawTwoFormPairing.TwoForm E from w.form (f (θ u))).compContinuousLinearMap
      (Df.comp D₁)=(show Ch13RawTwoFormPairing.TwoForm B from canonicalCotangentForm (E := F) (M := N) (u:C)) := by
    convert hPB using 1
    · apply ContinuousAlternatingMap.ext
      intro vs
      rfl
    · rfl
  change (show Ch13RawTwoFormPairing.TwoForm E from w.form (f (θ u))).compContinuousLinearMap
    (show B→L[ℝ]E from mfderiv IC IE r x)=(show Ch13RawTwoFormPairing.TwoForm B from canonicalCotangentForm (E := F) (M := N) x)
  rw [hR,hTensor]
  exact congrArg (fun p : C=>(show Ch13RawTwoFormPairing.TwoForm B from canonicalCotangentForm (E := F) (M := N) p)) (hval x hxU)

/-- Nonempty auxiliary representation of original9.3: actual cotangent
partial diffeomorphism, constructed from the ORIGINAL compact
Lagrangian, canonical form, actual tube and actual relative8.4.
Nonempty only supplies the old total partial-inverse representation;
the intrinsic original theorem below has no such premise. -/
theorem exists_weinstein_cotangent_partial [SigmaCompactSpace M] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ r : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N,zero p∈r.source ∧ S.inclusion p∈r.target ∧ r (zero p)=S.inclusion p) ∧
      ∀ q∈r.source,Form.pullback (E := B) r w.form q=canonicalCotangentForm (E := F) (M := N) q := by
  letI : LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional IE
  let g:=Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (M := M) (CompactExhaustion.choice M)
  obtain ⟨e,he⟩:=Ch09CompactLagrangianTube.exists_cotangent_tube S g w hLag
  have hz : ∀ p : N,zero p∈e.source:=fun p=>(he p).1
  have heq : ∀ p : N,e (zero p)=S.inclusion p:=fun p=>(he p).2
  let U:=tubeOpen e
  let S':=tubeZeroSubmanifold e hz
  let w₀:=restrict U (canonicalSymplectic (F := F) (N := N))
  let w₁:=tubePullback e w
  letI : SecondCountableTopology M:=ChartedSpace.secondCountable_of_sigmaCompact E M
  letI : T2Space U:=tubeOpen_t2 e
  letI : SecondCountableTopology U:=
    (Ch09IntrinsicCompactTube.openSubsetDiffeomorph IC IE e).toHomeomorph.secondCountableTopology
  letI : LocallyCompactSpace U:=Manifold.locallyCompact_of_finiteDimensional IC
  letI : SigmaCompactSpace U:=inferInstance
  have h₀ : IsLagrangianSubmanifold w₀ S':=canonical_tube_zero_lagrangian e hz
  have h₁ : IsLagrangianSubmanifold w₁ S':=original_tube_zero_lagrangian S w hLag e hz heq
  obtain ⟨θ,hθz,hθFix,hθPB,_⟩:=weinstein_relative_native_open_endpoint S' w₀ w₁ h₀ h₁
  have hn : Nonempty U:=⟨⟨zero (Classical.arbitrary N),hz _⟩⟩
  exact cotangent_endpoint S w e hz heq hn θ hθz hθFix hθPB

#print axioms cotangent_endpoint
#print axioms exists_weinstein_cotangent_partial
end CannasHarness.Smooth.Ch09WeinsteinCotangentEndpoint

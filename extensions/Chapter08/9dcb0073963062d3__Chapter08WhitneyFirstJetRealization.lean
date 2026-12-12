import CannasHarness.Chapter08PrescribedNormalAdditionGerm
import CannasHarness.Chapter09NoncompactNormalTube
import CannasHarness.Chapter13SmoothMetricExhaustion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08WhitneyFirstJetRealization
open Ch09NativeNormalFiber Ch09GeneralNormalAtlas Ch09GeneralNormalNative
open Ch08SmoothPrescribedNormalMap Ch08PrescribedNormalAdditionGerm
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
local notation "X" => OrthogonalNormalBundle S g
local instance : ChartedSpace E X := nativeAtlas S g
local instance : IsManifold IE ∞ X := native_manifold S g

/-- Globalize an ACTUAL whole-zero normal germ using the original
proper inclusion. This helper retains the actual pointwise germ map,
essential for a real prescribed-first-jet proof. -/
theorem globalize_actual_germ [Nonempty N] (f : X→M)
    (hz : ∀ p : N,f (orthogonalNormalPoint p 0)=S.inclusion p)
    (hloc : ∀ p : N,IsLocalDiffeomorphAt IE IE ∞ f (orthogonalNormalPoint p 0)) :
    ∃ e : PartialDiffeomorph IE IE X M ∞,
      (∀ p : N,orthogonalNormalPoint p 0∈e.source) ∧
      (∀ n : X,e n=f n) ∧ (∀ p : N,e (orthogonalNormalPoint p 0)=S.inclusion p) := by
  letI : Nonempty X := ⟨orthogonalNormalPoint (Classical.arbitrary N) 0⟩
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let i₀ : N→X := fun p=>orthogonalNormalPoint p 0
  have hi₀ : Continuous i₀ := by
    have h : Continuous (fun q : N=>(q,(⟨S.inclusion q,0⟩ : TangentBundle IE M))) :=
      continuous_id.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
        S.closedEmbedding.1.1.continuous)
    exact h.subtype_mk (fun q=>(i₀ q).2)
  obtain ⟨U,hU,hzU,hUlocal⟩ := Ch09CompactLagrangianTube.exists_open_local_domain i₀ f hloc
  have hfunc : f ∘ i₀=S.inclusion := funext hz
  have hproper : IsProperMap (f ∘ i₀) := by
    rw [hfunc]
    exact isProperMap_iff_isCompact_preimage.mpr
      ⟨S.closedEmbedding.1.1.continuous,fun C hC=>S.closedEmbedding.2.2 C hC⟩
  have hinj : Function.Injective (f ∘ i₀) := hfunc ▸ S.closedEmbedding.2.1
  obtain ⟨e,hez,_,heq,_⟩ := Ch09GlobalTubularGerm.exists_global_partialDiffeomorph IE IE
    (CompactExhaustion.choice M) i₀ hi₀ f U hU hzU hproper hinj hUlocal
  exact ⟨e,(fun p=>hez ⟨p,rfl⟩),heq,(fun p=>(heq _).trans (hz p))⟩

omit [SigmaCompactSpace M] in
/-- Composition of two actual native normal germs realizes the exact
prescribed ambient first jet. Both actual inverse maps come from the
proved native whole-zero partial diffeomorphisms. -/
theorem compose_first_jet (L : N→(E≃L[ℝ]E))
    (f₀ f₁ : X→M) (e₀ e₁ : PartialDiffeomorph IE IE X M ∞)
    (hz₀ : ∀ p : N,orthogonalNormalPoint p 0∈e₀.source)
    (hz₁ : ∀ p : N,orthogonalNormalPoint p 0∈e₁.source)
    (he₀ : ∀ n : X,e₀ n=f₀ n) (he₁ : ∀ n : X,e₁ n=f₁ n)
    (hbase₀ : ∀ p : N,e₀ (orthogonalNormalPoint p 0)=S.inclusion p)
    (hbase₁ : ∀ p : N,e₁ (orthogonalNormalPoint p 0)=S.inclusion p)
    (hD : ∀ p : N,(mfderiv IE IE f₁ (orthogonalNormalPoint p 0) : E→L[ℝ]E)=
      (L p).toContinuousLinearMap.comp (mfderiv IE IE f₀ (orthogonalNormalPoint p 0))) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      ∀ p : N,e (S.inclusion p)=S.inclusion p ∧
        (mfderiv IE IE e (S.inclusion p) : E→L[ℝ]E)=(L p).toContinuousLinearMap := by
  let e := e₀.symm.trans e₁
  have hinv₀ (p : N) : e₀.invFun (S.inclusion p)=orthogonalNormalPoint (S := S) (g := g) p 0 := by
    rw [←hbase₀ p]
    exact e₀.toPartialEquiv.left_inv (hz₀ p)
  have hinv₁ (p : N) : e₁.invFun (S.inclusion p)=orthogonalNormalPoint (S := S) (g := g) p 0 := by
    rw [←hbase₁ p]
    exact e₁.toPartialEquiv.left_inv (hz₁ p)
  have htarget₀ (p : N) : S.inclusion p∈e₀.target := by
    have h:=e₀.toPartialEquiv.map_source (hz₀ p)
    rwa [hbase₀] at h
  have htarget₁ (p : N) : S.inclusion p∈e₁.target := by
    have h:=e₁.toPartialEquiv.map_source (hz₁ p)
    rwa [hbase₁] at h
  have hsrc (p : N) : S.inclusion p∈e.source := by
    change S.inclusion p∈e₀.target ∧ e₀.invFun (S.inclusion p)∈e₁.source
    exact ⟨htarget₀ p,(hinv₀ p).symm ▸ hz₁ p⟩
  have htgt (p : N) : S.inclusion p∈e.target := by
    change S.inclusion p∈e₁.target ∧ e₁.invFun (S.inclusion p)∈e₀.source
    exact ⟨htarget₁ p,(hinv₁ p).symm ▸ hz₀ p⟩
  refine ⟨e,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨hsrc p,htgt p⟩
  intro p
  constructor
  · change e₁ (e₀.invFun (S.inclusion p))=S.inclusion p
    rw [hinv₀,hbase₁]
  let z : X := orthogonalNormalPoint p 0
  have he₀fun : (e₀ : X→M)=f₀ := funext he₀
  have he₁fun : (e₁ : X→M)=f₁ := funext he₁
  have hd₀ : (mfderiv IE IE e₀ z : E→L[ℝ]E)=mfderiv IE IE f₀ z :=
    congrArg (fun f : X→M=>(show E→L[ℝ]E from mfderiv IE IE f z)) he₀fun
  have hd₁ : (mfderiv IE IE e₁ z : E→L[ℝ]E)=mfderiv IE IE f₁ z :=
    congrArg (fun f : X→M=>(show E→L[ℝ]E from mfderiv IE IE f z)) he₁fun
  have hDiff₀ : e₀.toOpenPartialHomeomorph.MDifferentiable IE IE :=
    ⟨e₀.mdifferentiableOn (by simp),e₀.symm.mdifferentiableOn (by simp)⟩
  have hround := hDiff₀.comp_symm_deriv (htarget₀ p)
  change (mfderiv IE IE e₀ (e₀.invFun (S.inclusion p))).comp
    (mfderiv IE IE e₀.invFun (S.inclusion p))=ContinuousLinearMap.id ℝ E at hround
  rw [hinv₀,hd₀] at hround
  have hD₁ : MDifferentiableAt IE IE (e₁ : X→M) (e₀.invFun (S.inclusion p)) := by
    rw [hinv₀]
    exact e₁.mdifferentiableAt (by simp) (hz₁ p)
  have hChain := mfderiv_comp (S.inclusion p) hD₁
    (e₀.symm.mdifferentiableAt (by simp) (htarget₀ p))
  change (mfderiv IE IE (fun x : M=>e₁ (e₀.invFun x)) (S.inclusion p) : E→L[ℝ]E)=_ at hChain
  change (mfderiv IE IE (fun x : M=>e₁ (e₀.invFun x)) (S.inclusion p) : E→L[ℝ]E)=_
  rw [hChain,hinv₀,hd₁,hD,ContinuousLinearMap.comp_assoc,hround]
  rfl

/-- Actual neighborhood realization of a smooth prescribed original
ambient linear automorphism fixing the embedded tangent bundle.
Metric, local addition, both normal germs, global injectivity shrinkage,
native inverse maps and the exact first jet are ALL constructed.
The source need not be compact; properness is original Definition3.2. -/
theorem exists_actual_first_jet (L : N→(E≃L[ℝ]E))
    (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      ∀ p : N,e (S.inclusion p)=S.inclusion p ∧
        (mfderiv IE IE e (S.inclusion p) : E→L[ℝ]E)=(L p).toContinuousLinearMap := by
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    let e₀ : OpenPartialHomeomorph M M := OpenPartialHomeomorph.ofSet ∅ isOpen_empty
    let e : PartialDiffeomorph IE IE M M ∞ := {
      toPartialEquiv := e₀.toPartialEquiv
      open_source := e₀.open_source
      open_target := e₀.open_target
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
    exact ⟨e,(fun _ h=>by rcases h with ⟨p,_⟩;exact isEmptyElim p),fun p=>isEmptyElim p⟩
  · letI := hN
    letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
    let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
    letI := nativeAtlas S g
    letI := native_manifold S g
    obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
      Ch09NativeGlobalLocalAddition.exists_native_global_local_addition (E := E) (M := M)
    let f₀ := Ch09GeneralNormalAdditionGerm.addition S g A
    let f₁ := Ch08PrescribedNormalAdditionGerm.addition S g L A
    have hz₀ (p : N) : f₀ (orthogonalNormalPoint p 0)=S.inclusion p := hA0 _
    have hz₁ (p : N) : f₁ (orthogonalNormalPoint p 0)=S.inclusion p :=
      addition_zero S g L A hA0 p
    have hl₀ (p : N) : IsLocalDiffeomorphAt IE IE ∞ f₀ (orthogonalNormalPoint p 0) :=
      Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p (hvert _)
    have hl₁ (p : N) : IsLocalDiffeomorphAt IE IE ∞ f₁ (orthogonalNormalPoint p 0) :=
      isLocalDiffeomorphAt_zero S g L hL hFix A O hO hA hz hA0 p (hvert _)
    obtain ⟨e₀,he₀z,he₀f,he₀i⟩ := globalize_actual_germ S g f₀ hz₀ hl₀
    obtain ⟨e₁,he₁z,he₁f,he₁i⟩ := globalize_actual_germ S g f₁ hz₁ hl₁
    exact compose_first_jet S g L f₀ f₁ e₀ e₁ he₀z he₁z he₀f he₁f he₀i he₁i
      (fun p=>mfderiv_eq_prescribed_comp S g L hL hFix A O hO hA hz hA0 p (hvert _))

/-- Exact original Theorem8.5 statement, including its stated positive
codimension premise; the genuine construction even works without that
unneeded restriction. No Whitney extension or tube is assumed. -/
theorem whitney_extension_theorem_8_5 (L : N→(E≃L[ℝ]E)) :
    whitneyExtensionStatement S L := by
  intro _hdim hL hFix
  obtain ⟨e,hi,he⟩ := exists_actual_first_jet S L hL hFix
  exact ⟨e.toOpenPartialHomeomorph,(fun x hx=>(hi hx).1),e.contMDiffOn_toFun,e.contMDiffOn_invFun,he⟩

#print axioms globalize_actual_germ
#print axioms compose_first_jet
#print axioms exists_actual_first_jet
#print axioms whitney_extension_theorem_8_5
end CannasHarness.Smooth.Ch08WhitneyFirstJetRealization

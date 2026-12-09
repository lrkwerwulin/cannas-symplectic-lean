import CannasHarness.CodexAIGCChapter24NativeSliceReducedPairing

/-! Actual coordinate naturality: the genuine disk pullback has
smooth alternating coefficients and zero exterior derivative on its
open disk. No descended form is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology ChartedSpace

namespace CannasHarness.Smooth.Ch24FiniteSlice

section Alternating

variable {E A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The variable pullback of continuous alternating two-tensors
is smooth.  In finite dimension this follows by evaluating on a
genuine finite basis of the source. -/
theorem nativeAlt₂_comp_contDiffAt
    {q : A → E [⋀^Fin 2]→L[ℝ] ℝ} {l : A → A →L[ℝ] E} {a : A}
    (hq : ContDiffAt ℝ ∞ q a) (hl : ContDiffAt ℝ ∞ l a) :
    ContDiffAt ℝ ∞ (fun z ↦ (q z).compContinuousLinearMap (l z)) a := by
  let b := Module.finBasis ℝ A
  let W := Fin 2 → Fin (Module.finrank ℝ A)
  let C := A [⋀^Fin 2]→L[ℝ] ℝ
  let evalMap : C →ₗ[ℝ] (W → ℝ) :=
    {toFun := fun J w ↦ J (fun j ↦ b (w j))
     map_add' := by intro J K; ext w; rfl
     map_smul' := by intro t J; ext w; rfl}
  have hEval : Function.Injective evalMap := by
    intro J K h
    have hm := Module.Basis.ext_multilinear (f := J.toAlternatingMap.toMultilinearMap)
      (g := K.toAlternatingMap.toMultilinearMap) (fun _ ↦ b) (fun w ↦ congrFun h w)
    ext w
    exact DFunLike.congr_fun hm w
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective evalMap
    (LinearMap.ker_eq_bot.mpr hEval)
  let P := L.toContinuousLinearMap
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin 2 ↦ A) (fun _ : Fin 2 ↦ E) ℝ
  let r := fun z ↦ T (fun _ : Fin 2 ↦ l z) ((q z).toContinuousMultilinearMap)
  have hr : ContDiffAt ℝ ∞ r a := by
    apply ContDiffAt.clm_apply
    · have ht : ContDiff ℝ ∞ T := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin 2)
        (E := fun _ ↦ A →L[ℝ] E)
        (F := ((E [×2]→L[ℝ] ℝ) →L[ℝ] (A [×2]→L[ℝ] ℝ))) T
      exact ht.contDiffAt.comp a (contDiffAt_pi.2 (fun _ ↦ hl))
    · exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.contDiffAt.comp a hq
  have hV : ContDiffAt ℝ ∞ (fun z ↦ evalMap ((q z).compContinuousLinearMap (l z))) a := by
    apply contDiffAt_pi.2
    intro w
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ A) ℝ
      (fun j ↦ b (w j))).contDiff.contDiffAt.comp a hr
  have h := P.contDiff.contDiffAt.comp a hV
  have he : (fun z ↦ P (evalMap ((q z).compContinuousLinearMap (l z)))) =
      fun z ↦ (q z).compContinuousLinearMap (l z) := by
    funext z
    exact LinearMap.congr_fun hL _
  change ContDiffAt ℝ ∞ (fun z ↦ P (evalMap ((q z).compContinuousLinearMap (l z)))) a at h
  rwa [he] at h

end Alternating

variable {E A M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)

/-- An actual pullback on an open Euclidean domain is smooth and has
zero exterior derivative whenever the ambient form is closed. -/
theorem nativeEuclideanPullback_smooth_closed
    (α : Form E M 2) (hα : α.IsSmooth) (hcl : α.IsClosed)
    (f : A → M) (U : Set A) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,A) Iₑ ∞ f U) :
    ContDiffOn ℝ ∞ (nativeEuclideanPullback f α) U ∧
      ∀ a ∈ U, extDerivWithin (nativeEuclideanPullback f α) U a = 0 := by
  have point (a : A) (ha : a ∈ U) :
      ContDiffAt ℝ ∞ (nativeEuclideanPullback f α) a ∧
        extDerivWithin (nativeEuclideanPullback f α) U a = 0 := by
    let i := chartAt E (f a)
    let g := i ∘ f
    let q := Form.inChart α (f a)
    have hi : f a ∈ i.source := mem_chart_source E (f a)
    have ht : g a ∈ i.target := i.map_source hi
    have hfa : ContMDiffAt 𝓘(ℝ,A) Iₑ ∞ f a := (hf a ha).contMDiffAt (hU.mem_nhds ha)
    have hia : ContMDiffAt Iₑ Iₑ ∞ i (f a) :=
      ((contMDiffOn_chart (I := Iₑ) (n := ∞) (x := f a)) _ hi).contMDiffAt
        (i.open_source.mem_nhds hi)
    have hg : ContDiffAt ℝ ∞ g a := (hia.comp a hfa).contDiffAt
    have hq : ContDiffAt ℝ ∞ q (g a) :=
      (hα (f a) _ ht).contDiffAt (i.open_target.mem_nhds ht)
    have hn : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
    have hSm := nativeAlt₂_comp_contDiffAt (hq.comp a hg) (hg.fderiv_right hn)
    have hTail : nativeEuclideanPullback f α =ᶠ[𝓝 a]
        (fun w ↦ (q (g w)).compContinuousLinearMap (fderiv ℝ g w)) := by
      have hIn : ∀ᶠ w in 𝓝 a, f w ∈ i.source :=
        hfa.continuousAt.eventually_mem (i.open_source.mem_nhds hi)
      filter_upwards [hU.mem_nhds ha,hIn] with w hw hfw
      have hF := (hf w hw).contMDiffAt (hU.mem_nhds hw)
      have hJ : ContMDiffAt Iₑ Iₑ ∞ i (f w) :=
        ((contMDiffOn_chart (I := Iₑ) (n := ∞) (x := f a)) _ hfw).contMDiffAt
          (i.open_source.mem_nhds hfw)
      have hG := hJ.comp w hF
      have hI : ContMDiffAt Iₑ Iₑ ∞ i.symm (g w) :=
        ((contMDiffOn_chart_symm (I := Iₑ) (n := ∞) (x := f a)) _ (i.map_source hfw)).contMDiffAt
          (i.open_target.mem_nhds (i.map_source hfw))
      have hc : i.symm ∘ g =ᶠ[𝓝 w] f := by
        filter_upwards [hF.continuousAt.eventually_mem (i.open_source.mem_nhds hfw)] with w' hw'
        exact i.left_inv hw'
      have hd := mfderiv_comp w (hI.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
      rw [hc.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := Iₑ),mfderiv_eq_fderiv] at hd
      let J : E →L[ℝ] E := mfderiv Iₑ Iₑ i.symm (g w)
      let k : A →L[ℝ] E := fderiv ℝ g w
      change (α (f w)).compContinuousLinearMap (mfderiv 𝓘(ℝ,A) Iₑ f w) =
        ((α (i.symm (g w))).compContinuousLinearMap J).compContinuousLinearMap k
      have he : i.symm (g w) = f w := i.left_inv hfw
      let av : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun t ↦ α t
      have he' : av (i.symm (g w)) = av (f w) := congrArg av he
      change (av (f w)).compContinuousLinearMap (mfderiv 𝓘(ℝ,A) Iₑ f w) =
        ((av (i.symm (g w))).compContinuousLinearMap J).compContinuousLinearMap k
      rw [he',hd]
      ext r
      rfl
    refine ⟨hSm.congr_of_eventuallyEq hTail,?_⟩
    have hg₂ : ContDiffAt ℝ 2 g a := hg.of_le (by
      change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
    have hnat := extDeriv_pullback (hq.differentiableAt (by simp)) hg₂ (by simp)
    have heq₀ : extDerivWithin (nativeEuclideanPullback f α) U a =
        extDeriv (nativeEuclideanPullback f α) a := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_mem_nhds (hU.mem_nhds ha)]
    have heq₁ : extDerivWithin q i.target (g a) = extDeriv q (g a) := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_mem_nhds (i.open_target.mem_nhds ht)]
    have hzero : extDerivWithin q i.target (g a) = 0 := hcl (f a) _ ht
    rw [heq₀,hTail.extDeriv_eq,hnat,← heq₁,hzero]
    rfl
  exact ⟨fun a ha ↦ (point a ha).1.contDiffWithinAt,fun a ha ↦ (point a ha).2⟩

section ActualDisks

open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The certified actual disk pullback has smooth coefficients and
closed exterior derivative on the whole true model disk. -/
theorem NativeSmoothOverlapDisk.restrictedForm_smooth_closed
    (S : NativeSmoothOverlapDisk ψ μ p P A) (η : SymplecticForm E M) :
    let b : A → A [⋀^Fin 2]→L[ℝ] ℝ := S.restrictedForm η
    ContDiffOn ℝ ∞ b S.disk ∧ ∀ a ∈ S.disk, extDerivWithin b S.disk a = 0 :=
  nativeEuclideanPullback_smooth_closed η.form η.isSymplectic.1 η.isSymplectic.2.1
    S.param S.disk S.disk_open S.smooth_param

variable [CompactSpace G] [T2Space M]

/-- For every chart of the verified regular atlas, the actual local
pullback is smooth, closed, pointwise nondegenerate and invariant for
the actual stabilizer. Overlap pullback compatibility is the separate
exact theorem `NativeOverlapLiftPatch.restrictedForm_pullback`. -/
theorem NativeRegularDiskChart.local_reduced_form
    {hμ : IsMomentMap ψ η μ} {ξ : D →L[ℝ] ℝ} {hreg : NativeRegularMomentValue E μ ξ}
    (c : NativeRegularDiskChart hμ ξ hreg) (hα : ψ.IsSymplectic η) :
    let K := momentCutKernel μ c.base.val c.P
    let S := c.model
    let b : K → K [⋀^Fin 2]→L[ℝ] ℝ := S.restrictedForm η
    ContDiffOn ℝ ∞ b S.disk ∧
      (∀ a ∈ S.disk, extDerivWithin b S.disk a = 0) ∧
      (∀ a ∈ S.disk, ∀ v : K, (∀ w : K, Form.eval₂ (S.restrictedForm η) a v w = 0) → v = 0) ∧
      ∀ h : ψ.stabilizer c.base.val, ∀ a ∈ S.disk,
        Form.pullback (E := K) (S.linear h) (S.restrictedForm η) a = S.restrictedForm η a := by
  dsimp only
  obtain ⟨hs,hc⟩ := c.model.restrictedForm_smooth_closed η
  refine ⟨hs,hc,?_,?_⟩
  · intro a ha v hv
    let x : NativeMomentLevel μ ξ :=
      ⟨c.model.param a,(c.model.level_and_zero a ha).1.trans c.base.property⟩
    exact c.model.restrictedForm_nondegenerate hμ (hreg c.base) a ha (hreg x) v hv
  · intro h a ha
    exact c.model.restrictedForm_stabilizer_invariant hμ hα h a ha

end ActualDisks

end CannasHarness.Smooth.Ch24FiniteSlice
